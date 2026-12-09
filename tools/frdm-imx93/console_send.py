#!/usr/bin/env python3
"""Types a line into a serial console of the FRDM i.MX93 board.

Only writes; the board's answer shows up in the log of console_log.py,
which should be running (doc/running-images-on-imx93-frdm-board.md, D6
and D8). The line is ended with a carriage return, as a terminal's Enter
key sends it.
"""

import argparse

import serial

from console_log import DEFAULT_PORT


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("line", help="text to type, e.g. a command")
    parser.add_argument("--port", default=DEFAULT_PORT,
                        help=f"serial port (default: {DEFAULT_PORT})")
    parser.add_argument("--baud", type=int, default=115200)
    parser.add_argument("--no-enter", action="store_true",
                        help="do not end the line with a carriage return")
    args = parser.parse_args()

    text = args.line if args.no_enter else args.line + "\r"
    with serial.Serial(args.port, args.baud, timeout=1) as conn:
        conn.write(text.encode("utf-8"))
        conn.flush()


if __name__ == "__main__":
    main()
