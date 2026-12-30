//! Own the signed HTTP deployment until shutdown. Drop the owner before
//! draining the listener so a pending request cannot start a retired tool.

use super::{HttpServer, SocketAddr};
use sigil_runtime::ephemeral::pilot::companion::required::Required;

/// Sole owner of a signed HTTP generation. Unlike an ordinary listener,
/// this handle always withdraws and drains the tool before releasing it.
pub struct RequiredServer {
    address: SocketAddr,
    running: Option<(Required, HttpServer)>,
}

impl RequiredServer {
    pub(super) fn new(server: HttpServer, owner: Required) -> Self {
        Self {
            address: server.tcp_addr(),
            running: Some((owner, server)),
        }
    }

    pub fn tcp_addr(&self) -> SocketAddr {
        self.address
    }

    pub fn shutdown(self) {
        drop(self)
    }
}

impl Drop for RequiredServer {
    fn drop(&mut self) {
        if let Some((owner, listener)) = self.running.take() {
            // A connection still reading its frame has only a weak handle.
            drop(owner);
            listener.shutdown();
        }
    }
}
