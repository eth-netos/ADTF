#!/usr/bin/env python3
"""Logs a serial console of the FRDM i.MX93 board to a file.

Start it before the board is powered on, so that nothing printed during
boot is missed (doc/running-images-on-imx93-frdm-board.md, D8). Every
line in the log starts with the time it began. If the serial port is
missing or disappears, the logger waits for it and reopens it, and notes
that in the log.

The port is not opened exclusively, so that console_send.py can write to
it while this logger reads from it. Only this logger should read from it.
"""

import argparse
import datetime
import os
import signal
import sys
import time

import serial

DEFAULT_PORT = (
    "/host-dev/serial/by-id/usb-1a86_USB_Dual_Serial_58BE031635-if00"
)
DEFAULT_LOG_DIR = os.path.expanduser("~/board-logs")


def timestamp():
    return datetime.datetime.now().isoformat(timespec="milliseconds")


class TimestampedLog:
    """Writes text to a file, starting every line with a timestamp."""

    def __init__(self, path):
        self.file = open(path, "a", encoding="utf-8")
        self.at_line_start = True

    def write(self, text):
        for char in text:
            if char == "\r":
                continue
            if self.at_line_start:
                self.file.write(f"[{timestamp()}] ")
                self.at_line_start = False
            self.file.write(char)
            if char == "\n":
                self.at_line_start = True
        self.file.flush()

    def note(self, message):
        """Writes a line of the logger's own, marked with "#"."""
        if not self.at_line_start:
            self.write("\n")
        self.write(f"# console_log: {message}\n")


def default_log_path():
    stamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
    return os.path.join(DEFAULT_LOG_DIR, f"console-{stamp}.log")


def point_latest_link(log_path):
    """Points <log dir>/latest.log at the log file."""
    link = os.path.join(os.path.dirname(log_path), "latest.log")
    try:
        os.remove(link)
    except FileNotFoundError:
        pass
    os.symlink(os.path.basename(log_path), link)


def run(port, baud, log):
    stop = False

    def request_stop(signum, frame):
        nonlocal stop
        stop = True

    signal.signal(signal.SIGTERM, request_stop)
    signal.signal(signal.SIGINT, request_stop)

    log.note(f"started, port {port}, {baud} baud")
    reported_missing = False
    while not stop:
        try:
            conn = serial.Serial(port, baud, timeout=0.1)
        except (OSError, serial.SerialException) as error:
            if not reported_missing:
                log.note(f"cannot open port, waiting for it: {error}")
                reported_missing = True
            time.sleep(0.05)
            continue
        log.note("port open")
        reported_missing = False
        try:
            while not stop:
                data = conn.read(4096)
                if data:
                    log.write(data.decode("utf-8", errors="replace"))
        except (OSError, serial.SerialException) as error:
            log.note(f"port lost: {error}")
        finally:
            conn.close()
    log.note("stopped")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--port", default=DEFAULT_PORT,
                        help=f"serial port (default: {DEFAULT_PORT})")
    parser.add_argument("--baud", type=int, default=115200)
    parser.add_argument("--log",
                        help="log file (default: a new file "
                             f"console-<time>.log in {DEFAULT_LOG_DIR}, "
                             "which latest.log there then points to)")
    args = parser.parse_args()

    if args.log:
        log_path = args.log
    else:
        os.makedirs(DEFAULT_LOG_DIR, exist_ok=True)
        log_path = default_log_path()
        point_latest_link(log_path)
    print(f"Logging {args.port} to {log_path}", file=sys.stderr)
    run(args.port, args.baud, TimestampedLog(log_path))


if __name__ == "__main__":
    main()
