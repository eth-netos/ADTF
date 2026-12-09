This folder contains scripts and instructions for setting up a docker container for agent-based development of this project.
We assume that you are working from a laptop and have a desktop or server machine with a few hundred GB of free disk space, and that you can log into that machine (called "host" in this document) via ssh keys registered via `ssh-agent` and copied to the host using `ssh-copy-id`.

This folder contains the few files that you will need on the host *outside* of the container. Start by copying them from your laptop to the host:

```
rsync -avz --delete /your/path/to/ADTF/setup/adtf3-sandbox/ username@yourserver:/path/to/setupstuff/adtf3-sandbox/
```

Note that this command will delete files at the host path that are not in the source path (first argument).

Then ssh into the host and cd into the `docker` subfolder of this setup folder you just copied. Run `ls` to confirm that it contains only one file, `Dockerfile`.

In that directory, run

```
docker build -t "$(whoami)-adtf3-image" .
```

Note that we prefix all names used by docker with `$(whoami)`, because on servers, the docker names of images, volumes and containers are one same namespace shared among all users.

After that, `docker images` should display all images you have, including the one you just built.

Next, we need to create a volume for the container. If we don't create a volume explicitly, docker will create one in its default location (which might be a small system partition instead of your potentially bigger home partition).
In this example, we create the volume in our home folder:

```
mkdir ~/docker-volumes/
truncate -s 1T ~/docker-volumes/adtf3-volume.img
mkfs.ext4 -E root_owner=1000:1000 ~/docker-volumes/adtf3-volume.img
mkdir -p ~/docker-volumes/adtf3-mnt
echo "$HOME/docker-volumes/adtf3-volume.img  $HOME/docker-volumes/adtf3-mnt  ext4  loop,nofail  0 0" | sudo tee -a /etc/fstab
sudo mount $HOME/docker-volumes/adtf3-mnt
sudo systemctl daemon-reload # as per hint printed by mount
cd ~/docker-volumes/adtf3-mnt/
sudo mkdir home-ubuntu tmp var-tmp
sudo chown --reference=. home-ubuntu tmp var-tmp
sudo chmod 1777 tmp var-tmp
cd ~
docker volume create --driver local \
  --opt type=none --opt o=bind --opt device=$HOME/docker-volumes/adtf3-mnt \
  "$(whoami)-adtf3-volume"
```

A few hundred gigabytes should probably suffice, but for convenience we just used 1T.
The `truncate` command generates a sparse file, so it does not consume all the space up-front.
Note: The `.img` file created by `truncate` has nothing to do with the docker "image", in docker language, that's a *volume*.
Note also that `ls -lh ~/docker-volumes/adtf3-volume.img` shows the maximum size of the volume, and if you want to get the current actual size, you need to run `du -h ~/docker-volumes/adtf3-volume.img`.

To list your volumes, including the one just created:

```
docker volume inspect --format '{{.Name}}: {{or .Options.device .Mountpoint}}' $(docker volume ls -q)
```

This prints `.Options.device` whenever a custom path is configured, and falls back to `.Mountpoint` for standard Docker-managed volumes.

Now, let's create and start the container:

```
docker run -dit --init --name "$(whoami)-adtf3-sandbox" \
  --cap-drop ALL --security-opt no-new-privileges \
  --pids-limit 4096 --memory 24g \
  --read-only \
  -p 127.0.0.1::8100 \
  --mount type=volume,source="$(whoami)-adtf3-volume",target=/home/ubuntu,volume-subpath=home-ubuntu \
  --mount type=volume,source="$(whoami)-adtf3-volume",target=/tmp,volume-subpath=tmp \
  --mount type=volume,source="$(whoami)-adtf3-volume",target=/var/tmp,volume-subpath=var-tmp \
  --device-cgroup-rule='c 189:* rmw' \
  --device-cgroup-rule='c 166:* rmw' \
  -v /dev/bus/usb:/dev/bus/usb \
  -v /dev:/host-dev:ro \
  "$(whoami)-adtf3-image"
```

Make sure you set the memory limit well below the available RAM on your host machine. If you ask an agent to write Lean proofs about assembly code, it is likely to call `simp` on expressions that unfold to such huge terms that Lean consumes seemingly unbounded amounts of RAM, which can lock up your container, and if the memory limit of the container is too big, it can also lock up your host so that you cannot even ssh into it anymore.

The `--read-only` flag enforces that this container can only write to locations given as mounted volumes, instead of everywhere under `/` (even though not being root already limits writes to most locations under `/`). Without this flag, writes would go into an additional writable image layer somewhere in docker's images folder, which might fill up the system partition faster than you like.
And the three `--mount` options make sure `/tmp`, `/var/tmp`, and `/home/ubuntu` all write to the `.img`-file-backed volume we created above.

Claude's explanation of what each option does:

- `-d` (detach) runs the container in the background and returns you to your shell.
- `-i` keeps the main process's input open, and `-t` gives it a terminal. Together they keep the idle `bash` from exiting, so the container stays up.
- `--init` runs a tiny init process as PID 1, which passes on signals and cleans up finished processes.
- `--name` gives the container its name.
- `--cap-drop ALL` removes all Linux capabilities, and `--security-opt no-new-privileges` prevents gaining privileges through setuid programs.
- `--pids-limit` and `--memory` cap the number of processes and the memory, so a runaway agent can't take down the server.
- `-p 127.0.0.1::8100` publishes port 8100 on the server's loopback only. 8100 must match the `--port` of `code serve-web` described later. The server port is left empty, so Docker picks a free one and users can't clash. It changes every time the container starts.
- `--mount` attaches the volume as the home directory. If the volume does not exist yet, it is automatically created.
- The last argument is the image.

To list all containers (`-a` to include stopped ones):

```bash
docker ps -a
```

The above commands are all one-time setup commands. On the other hand, these are the commands you'll need more regularly:

* `./new-shell.sh`: Creates a new shell inside the container (best used in a new tmux tab, tmux running on the host)
* `./serve-web.sh`: Starts a server for a browser-based VS code UI, allowing you to inspect the code the agent is working on
* `docker stop "$(whoami)-adtf3-sandbox"`: stops the container (needed eg if it ran out of memory), the volume persists
* `docker start "$(whoami)-adtf3-sandbox"`: restarting the container (needed eg after `stop`, after a docker update that restarted docker, or after a host reboot)

In a new shell in the container (started with `newshell.sh`), you can now also use `df -h ~` to check if the size of the home directory is indeed limited to the size we specified before.

If your host machine performs automatic updates, each update of docker will kill all your docker containers. And if you don't restart docker within 4 hours, all running Claude sessions will get their "environment deleted", so that you can still read the log, but not continue the sessions.
Therefore, it can make sense to disable automatic updates for docker (but you need to remember to update docker manually!).
To disable automatic docker updates:

```
sudo apt-mark hold docker-ce docker-ce-cli containerd.io docker-buildx-plugin docker-compose-plugin
```

On machines [managed by ETH D-INFK ISG](https://isg.inf.ethz.ch/Main/ServicesDesktopsAndLaptopsLinux), it can also be helpful to run `sudo update-status`, which lists the update policy and status, including packages on hold.

To update docker manually:

```
sudo apt-mark unhold docker-ce docker-ce-cli containerd.io docker-buildx-plugin docker-compose-plugin
sudo apt update && sudo apt upgrade
```

and then to put the packages on hold again.

Note that in this project, the main author and committer of each commit must be a human. It is ok to instruct an AI bot to write the commit, but it needs a `Co-Authored-By:` commit message trailer to indicate the bot name and model, and the main committer and author must be the human who prompted the bot, so it is recommended to run these commands in the container, replacing the placeholders:

```
git config --global user.name  "Your Name"
git config --global user.email you@example.org
```

In a new shell inside the container, install Claude (or whatever your favorite LLM agent is):

```
curl -fsSLo /tmp/install-claude.sh https://claude.ai/install.sh
cat /tmp/install-claude.sh
bash /tmp/install-claude.sh
```

Run `claude auth login` once and use your browser to get an authentication key and paste it in the terminal. This key is the only secret that needs to be inside the container.

Still in the container, do:

```
mkdir ~/repos
cd ~/repos
git init -b main --bare ADTF.git
```

This creates a bare git repo that can be used as a "hub" inside the container in case several agents' clones need to share or synchronize their work. It can also be used to get the code back onto your laptop, and onto GitHub or GitLab from there.

Now, on your laptop, assuming you have already cloned the ADTF repo, cd into it, and add the bare hub repo in the container as a remote:

```
git remote add adtf3-sandbox username@yourserver:/home/ubuntu/repos/ADTF.git
git config remote.adtf3-sandbox.uploadpack  'docker exec -i "$(whoami)-adtf3-sandbox" /usr/bin/git-upload-pack'
git config remote.adtf3-sandbox.receivepack 'docker exec -i "$(whoami)-adtf3-sandbox" /usr/bin/git-receive-pack'
```

And push it from the laptop into the container on the server:

```
git push adtf3-sandbox main
```

And again in the container: Clone the bare hub repo into a working copy for the first feature (`feat1`) you want to implement:

```
git clone ~/repos/ADTF.git ~/repos/ADTF-feat1
```

To start a remote-control session that can be opened in the browser as well as on the smartphone app, cd into the directory that this session should work in (easiest: `~/repos/`), and run

```
claude remote-control --permission-mode auto
```
