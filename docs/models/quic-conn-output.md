# `quic_conn_output`

[RFC 9002 §7.8](https://www.rfc-editor.org/rfc/rfc9002.html#section-7.8) calls
for suppressing window growth when an application or flow-control limit
leaves room in the congestion window. [RFC 9002 Appendix A.8](https://www.rfc-editor.org/rfc/rfc9002.html#appendix-A.8)
calls for a timer update when anti-amplification credit blocks sending.

`quic_conn_output` assesses an empty build after a successful initial history
reservation when the connection is active, its Application transmit space is
usable, and the action buffer, sent-packet ring, and amplification budget
permit a send. A full window clears the underuse flag. A positive residual
window sets the flag if the application and flow-control eligibility query
reports no pending work and all usable transmit spaces have exhausted their
CRYPTO work and have no PTO probe pending. With ready work and a positive
residual below the 1200-byte congestion admission threshold, the sender clears
the flag. With ready work and a residual at or above the threshold, an empty
build supplies no congestion assessment. External stops and failed builds
preserve the preceding observation.

An ordinarily admitted SEND that fills the window clears the flag after the
sender commits its action. A server with less than one datagram of
anti-amplification credit updates its timer before the action-room check.
The post-send credit check uses the updated transmit byte count.
