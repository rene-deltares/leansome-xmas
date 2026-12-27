# syntax=docker/dockerfile:1
FROM debian:stable-slim

SHELL ["/bin/bash", "-c"]

RUN --mount=type=cache,target=/var/cache/apt,sharing=locked \
    --mount=type=cache,target=/var/lib/apt/lists,sharing=locked <<EOF
set -eo pipefail
rm -f /etc/apt/apt.conf.d/docker-clean
apt-get update
apt-get install -y --no-install-recommends bat ca-certificates curl gh git gnu-which ripgrep
ln -s /usr/bin/batcat /usr/local/bin/bat
EOF

RUN <<EOF
set -eo pipefail
groupadd --gid 1000 dev
useradd --uid 1000 --gid dev --create-home --shell /bin/bash dev

cat >> /etc/bash.bashrc <<'BASHRC_EOF'
# Save bash history before each prompt
HISTFILE="$HOME/.bash-history/history"
shopt -s histappend
PROMPT_COMMAND+=('history -a')
BASHRC_EOF
EOF

RUN --mount=type=tmpfs,target=/tmp/elan <<EOF
set -eo pipefail
curl -fsSL https://elan.lean-lang.org/elan-init.sh | ELAN_HOME=/tmp/elan sh -s -- -y --no-modify-path --default-toolchain none
cp -a /tmp/elan/bin/* /usr/local/bin/
EOF

USER dev

# Create mount points for volume mounts in home directory.
RUN umask 077 && mkdir -p \
    /home/dev/.bash-history \
    /home/dev/.cache \
    /home/dev/.copilot \
    /home/dev/.elan \
    /home/dev/.vscode-server

# Install lean and lake using elan
RUN elan default stable

ENV PATH="/home/dev/.local/bin:${PATH}"

RUN <<EOF
set -eo pipefail
curl -fsSL https://astral.sh/uv/install.sh | sh
uv python install 3.15
EOF

RUN <<EOF
set -eo pipefail
uv tool install ruff
uv tool install ty
EOF