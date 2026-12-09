# Experiment 000008: Manually logging into the already-running Linux

Commit: b6d79f45c3

With the Linux still running from 000007 (but the logger stopped by the agent), manually logged into the Linux on the board as follows:

```
ubuntu@e4e2e7fb684f:~$ picocom -b 115200 /host-dev/serial/by-id/usb-1a86_USB_Dual_Serial_58BE031635-if00             
picocom v3.1                                                                                                         
                                                                                                                     
port is        : /host-dev/serial/by-id/usb-1a86_USB_Dual_Serial_58BE031635-if00                                     
flowcontrol    : none                                                                                                
baudrate is    : 115200                                                                                              
parity is      : none                                                                                                
databits are   : 8                                                                                                   
stopbits are   : 1                                                                                                   
escape is      : C-a                                                                                                 
local echo is  : no                                                                                                  
noinit is      : no                                                                                                  
noreset is     : no                                                                                                  
hangup is      : no                                                                                                  
nolock is      : no                                                                                                  
send_cmd is    : sz -vv                                                                                              
receive_cmd is : rz -vv -E                                                                                           
imap is        :                                                                                                     
omap is        :                                                                                                     
emap is        : crcrlf,delbs,                                                                                       
logfile is     : none                                                                                                
initstring     : none                                                                                                
exit_after is  : not set                                                                                             
exit is        : no                                                                                                  
                                                                                                                     
Type [C-a] [C-h] to see available commands                                                                           
Terminal ready                                                                                                       
                                                                                                                     
root@imx93-11x11-lpddr4x-frdm:~# ls                                                                                  
root@imx93-11x11-lpddr4x-frdm:~# ls /                                                                                
bin    dev    home   lib    mnt    root   sbin   tmp    var                                                          
boot   etc    init   media  proc   run    sys    usr                                                                 
root@imx93-11x11-lpddr4x-frdm:~# free -m                                                                             
              total        used        free      shared  buff/cache   available                                      
Mem:        2018828       57596     1937056       16220       24176     1907244                                      
Swap:             0           0           0                                                                          
root@imx93-11x11-lpddr4x-frdm:~# top                                                                                 
Mem: 81772K used, 1937056K free, 16220K shrd, 0K buff, 16220K cached                                                 
CPU:   0% usr   0% sys   0% nic 100% idle   0% io   0% irq   0% sirq         
...
```

To get out of picocom: Ctrl-A, then Ctrl-X
