# Seven-profile development replays

This snapshot records successful development replays through 14 December 2026. Each result applies to the linked build named in its evidence. Later changes to code, calls, layouts or assumptions require a new check against the target build.

The [CI heatmap](../../README.md) counts proof cells from the generated tick tables. A development replay here does not award a tick. [Section 8 of the pinned standard](https://github.com/bitminetech/asm-standard/blob/0db3e07f58a9ba89c5b6a46925b179de265ee7e8/ARCHITECTURE.md#8-proofs) defines the proof obligations.

## RV64 model qualification

The historical seven-profile totals include RV64 replays against cached modules.
The [source audit](../models/isa.md#rv64-source-audit-on-14-december-2026)
found a difference in four platform hook definitions. CI excludes these RV64
results. The official heatmap counts only current-build checks for registered
targets. [CI verification procedure](ci-verification.md)

## Reading the results

- Each function counts once when all seven profiles have replayed. The profiles cover Linux, Windows and macOS on x86-64 and ARM64, plus Linux on RV64.
- Two replays assume the stated asm-crypto callee guarantees. Those dependencies still need independent proof.
- Two historical results need a caller alignment recheck. The table keeps those results visible to distinguish prior coverage from readiness for the next build.
- Partial results and runtime tests do not contribute to the seven-profile count. A dash means this index has no completed replay count for that function.
- Function links open the requirements. Evidence links open the corresponding proof notes when available.

## Certificates

| Function | Replayed profiles | Development status | Evidence |
|---|---:|---|---|
| [`quic_bytes_is`](../reference/certificates.md#function-quic_bytes_is) | 7/7 | Alignment recheck pending | [Notes](quic-bytes-is.md) |
| [`quic_cert_alg`](../reference/certificates.md#function-quic_cert_alg) | 7/7 | Replayed | [Notes](quic-cert-alg.md) |
| [`quic_cert_build`](../reference/certificates.md#function-quic_cert_build) | — | Open | — |
| [`quic_cert_check`](../reference/certificates.md#function-quic_cert_check) | — | Open | — |
| [`quic_cert_exts`](../reference/certificates.md#function-quic_cert_exts) | — | Open | — |
| [`quic_cert_selfsig`](../reference/certificates.md#function-quic_cert_selfsig) | — | Open | — |
| [`quic_cert_spki`](../reference/certificates.md#function-quic_cert_spki) | — | Open | — |
| [`quic_cert_verify`](../reference/certificates.md#function-quic_cert_verify) | — | Open | — |
| [`quic_der_digits`](../reference/certificates.md#function-quic_der_digits) | 7/7 | Replayed | [Notes](quic-der-digits.md) |
| [`quic_der_int_get`](../reference/certificates.md#function-quic_der_int_get) | 7/7 | Replayed | [Notes](quic-der-int-get.md) |
| [`quic_der_int_put`](../reference/certificates.md#function-quic_der_int_put) | 7/7 | Replayed | — |
| [`quic_der_next`](../reference/certificates.md#function-quic_der_next) | 7/7 | Replayed | [Notes](quic-der-next.md) |
| [`quic_der_sig_get`](../reference/certificates.md#function-quic_der_sig_get) | 7/7 | Replayed | [Notes](quic-der-sig-get.md) |
| [`quic_der_sig_put`](../reference/certificates.md#function-quic_der_sig_put) | 7/7 | Replayed | — |
| [`quic_der_take`](../reference/certificates.md#function-quic_der_take) | 7/7 | Replayed | [Notes](quic-der-take.md) |
| [`quic_der_time`](../reference/certificates.md#function-quic_der_time) | — | Open | — |
| [`quic_der_wrap`](../reference/certificates.md#function-quic_der_wrap) | 7/7 | Replayed | [Notes](quic-der-wrap.md) |
| [`quic_ext_understood`](../reference/certificates.md#function-quic_ext_understood) | 7/7 | Replayed | [Notes](quic-ext-understood.md) |
| [`quic_host_verify`](../reference/certificates.md#function-quic_host_verify) | — | Open | — |
| [`quic_low_s`](../reference/certificates.md#function-quic_low_s) | 7/7 | Replayed | [Notes](quic-low-s.md) |
| [`quic_pb_key`](../reference/certificates.md#function-quic_pb_key) | 7/7 | Replayed | [Notes](quic-pb-key.md) |

## Connections

| Function | Replayed profiles | Development status | Evidence |
|---|---:|---|---|
| [`quic_close_timer`](../reference/connections.md#function-quic_close_timer) | 7/7 | Replayed | [Notes](quic-close-timer.md) |
| [`quic_confirm`](../reference/connections.md#function-quic_confirm) | — | Open | — |
| [`quic_conn_close`](../reference/connections.md#function-quic_conn_close) | 7/7 | Replayed | [Notes](quic-conn-close.md) |
| [`quic_conn_drain`](../reference/connections.md#function-quic_conn_drain) | 7/7 | Replayed | [Notes](quic-conn-drain.md) |
| [`quic_conn_find`](../reference/connections.md#function-quic_conn_find) | 7/7 | Replayed | [Notes](quic-conn-find.md) |
| [`quic_conn_find_odcid`](../reference/connections.md#function-quic_conn_find_odcid) | Partial | Recheck required | [Notes](quic-conn-find-odcid.md) |
| [`quic_conn_free`](../reference/connections.md#function-quic_conn_free) | — | Open | [Notes](quic-conn-free.md) |
| [`quic_conn_new`](../reference/connections.md#function-quic_conn_new) | — | Open | [Notes](quic-conn-new.md) |
| [`quic_discard_space`](../reference/connections.md#function-quic_discard_space) | — | Open | — |
| [`quic_idle_reset`](../reference/connections.md#function-quic_idle_reset) | 7/7 | Replayed | [Notes](quic-idle-reset.md) |
| [`quic_pto_period`](../reference/connections.md#function-quic_pto_period) | 7/7 | Replayed | [Notes](quic-pto-period.md) |
| [`quic_space`](../reference/connections.md#function-quic_space) | 7/7 | Replayed | [Notes](quic-space.md) |

## Node

| Function | Replayed profiles | Development status | Evidence |
|---|---:|---|---|
| [`quic_action`](../reference/node.md#function-quic_action) | Partial | Recheck required | — |
| [`quic_alloc_slot`](../reference/node.md#function-quic_alloc_slot) | 7/7 | Replayed | [Notes](quic-alloc-slot.md) |
| [`quic_check_addr`](../reference/node.md#function-quic_check_addr) | 7/7 | Replayed | — |
| [`quic_check_event`](../reference/node.md#function-quic_check_event) | — | Open | — |
| [`quic_conn`](../reference/node.md#function-quic_conn) | — | Open | — |
| [`quic_conn_at`](../reference/node.md#function-quic_conn_at) | 7/7 | Replayed | [Notes](quic-conn-at.md) |
| [`quic_conn_deadline`](../reference/node.md#function-quic_conn_deadline) | — | Open | — |
| [`quic_conn_handle`](../reference/node.md#function-quic_conn_handle) | 7/7 | Replayed | [Notes](quic-conn-handle.md) |
| [`quic_conn_index`](../reference/node.md#function-quic_conn_index) | 7/7 | Replayed | [Notes](quic-conn-index.md) |
| [`quic_conn_tell`](../reference/node.md#function-quic_conn_tell) | — | Open | — |
| [`quic_conn_timers`](../reference/node.md#function-quic_conn_timers) | — | Open | — |
| [`quic_connections`](../reference/node.md#function-quic_connections) | — | Open | — |
| [`quic_copy`](../reference/node.md#function-quic_copy) | 7/7 | Replayed | [Notes](quic-copy.md) |
| [`quic_equal`](../reference/node.md#function-quic_equal) | 7/7 | Aligned replay at `a9e70b6` | [Notes](quic-equal.md) |
| [`quic_event`](../reference/node.md#function-quic_event) | — | Open | — |
| [`quic_get24`](../reference/node.md#function-quic_get24) | 7/7 | Replayed | [Notes](quic-get24.md) |
| [`quic_handle`](../reference/node.md#function-quic_handle) | 7/7 | Replayed | [Notes](quic-handle.md) |
| [`quic_heap_alloc`](../reference/node.md#function-quic_heap_alloc) | 3/7 | ARM64 | [Notes](quic-heap-alloc.md) |
| [`quic_heap_free`](../reference/node.md#function-quic_heap_free) | 7/7 | Replayed | [Notes](quic-heap-free.md) |
| [`quic_heap_room`](../reference/node.md#function-quic_heap_room) | Partial | Recheck required | — |
| [`quic_init`](../reference/node.md#function-quic_init) | — | Open | — |
| [`quic_layout`](../reference/node.md#function-quic_layout) | 6/7 | RV64 pending | [Notes](quic-layout.md) |
| [`quic_on_close`](../reference/node.md#function-quic_on_close) | — | Open | — |
| [`quic_on_dial`](../reference/node.md#function-quic_on_dial) | — | Open | — |
| [`quic_put16`](../reference/node.md#function-quic_put16) | 7/7 | Replayed | [Notes](quic-put16.md) |
| [`quic_put24`](../reference/node.md#function-quic_put24) | 7/7 | Replayed | [Notes](quic-put24.md) |
| [`quic_random`](../reference/node.md#function-quic_random) | — | Open | — |
| [`quic_reseed`](../reference/node.md#function-quic_reseed) | — | Open | — |
| [`quic_room`](../reference/node.md#function-quic_room) | 7/7 | Replayed | — |
| [`quic_slot`](../reference/node.md#function-quic_slot) | Partial | Recheck required | [Notes](quic-slot.md) |
| [`quic_state_size`](../reference/node.md#function-quic_state_size) | — | Open | — |
| [`quic_step`](../reference/node.md#function-quic_step) | — | Open | — |
| [`quic_stream`](../reference/node.md#function-quic_stream) | — | Open | — |
| [`quic_stream_at`](../reference/node.md#function-quic_stream_at) | 7/7 | Replayed | [Notes](quic-stream-at.md) |
| [`quic_stream_handle`](../reference/node.md#function-quic_stream_handle) | 7/7 | Replayed | — |
| [`quic_stream_index`](../reference/node.md#function-quic_stream_index) | 7/7 | Replayed | [Notes](quic-stream-index.md) |
| [`quic_vget`](../reference/node.md#function-quic_vget) | 7/7 | Replayed | [Notes](quic-vget.md) |
| [`quic_vlen`](../reference/node.md#function-quic_vlen) | 7/7 | Replayed | [Notes](quic-vlen.md) |
| [`quic_vput2`](../reference/node.md#function-quic_vput2) | 7/7 | Replayed | [Notes](quic-vput2.md) |
| [`quic_wake_at`](../reference/node.md#function-quic_wake_at) | Partial | Recheck required | — |
| [`quic_zero`](../reference/node.md#function-quic_zero) | 7/7 | Replayed | [Notes](quic-zero.md) |

## Packet Protection

| Function | Replayed profiles | Development status | Evidence |
|---|---:|---|---|
| [`quic_derive_keys`](../reference/packet-protection.md#function-quic_derive_keys) | — | Open | — |
| [`quic_expand_label`](../reference/packet-protection.md#function-quic_expand_label) | — | Open | — |
| [`quic_hp_mask`](../reference/packet-protection.md#function-quic_hp_mask) | 7/7 | Conditional on asm-crypto | [Linked profiles](../../lean/Proofs/QuicHpMaskLinkedProfiles.lean) |
| [`quic_initial_derive`](../reference/packet-protection.md#function-quic_initial_derive) | — | Open | — |
| [`quic_initial_keys`](../reference/packet-protection.md#function-quic_initial_keys) | — | Open | — |
| [`quic_mask_header`](../reference/packet-protection.md#function-quic_mask_header) | 7/7 | Replayed | [Notes](quic-mask-header.md) |
| [`quic_nonce`](../reference/packet-protection.md#function-quic_nonce) | 7/7 | Replayed | [Notes](quic-nonce.md) |
| [`quic_open`](../reference/packet-protection.md#function-quic_open) | — | Open | — |
| [`quic_packet_open`](../reference/packet-protection.md#function-quic_packet_open) | — | Open | — |
| [`quic_packet_seal`](../reference/packet-protection.md#function-quic_packet_seal) | — | Open | — |
| [`quic_pn_decode`](../reference/packet-protection.md#function-quic_pn_decode) | 7/7 | Replayed | [Notes](quic-pn-decode.md) |
| [`quic_retry_tag`](../reference/packet-protection.md#function-quic_retry_tag) | — | Open | — |
| [`quic_seal`](../reference/packet-protection.md#function-quic_seal) | — | Open | — |
| [`quic_unprotect`](../reference/packet-protection.md#function-quic_unprotect) | — | Open | — |

## Packets

| Function | Replayed profiles | Development status | Evidence |
|---|---:|---|---|
| [`quic_accept`](../reference/packets.md#function-quic_accept) | — | Open | — |
| [`quic_ack_frame`](../reference/packets.md#function-quic_ack_frame) | — | Open | — |
| [`quic_add_ref`](../reference/packets.md#function-quic_add_ref) | 7/7 | Replayed | [Notes](quic-add-ref.md) |
| [`quic_app_frames`](../reference/packets.md#function-quic_app_frames) | — | Open | — |
| [`quic_app_pending`](../reference/packets.md#function-quic_app_pending) | 7/7 | Replayed | — |
| [`quic_cid_put`](../reference/packets.md#function-quic_cid_put) | 7/7 | Replayed | [Notes](quic-cid-put.md) |
| [`quic_conn_output`](../reference/packets.md#function-quic_conn_output) | — | Open | — |
| [`quic_crx_touches`](../reference/packets.md#function-quic_crx_touches) | 7/7 | Replayed | [Notes](quic-crx-touches.md) |
| [`quic_datagram`](../reference/packets.md#function-quic_datagram) | — | Open | — |
| [`quic_elicit`](../reference/packets.md#function-quic_elicit) | 7/7 | Replayed | [Notes](quic-elicit.md) |
| [`quic_frame_ack`](../reference/packets.md#function-quic_frame_ack) | — | Open | [Notes](quic-frame-ack.md) |
| [`quic_frame_close`](../reference/packets.md#function-quic_frame_close) | — | Open | — |
| [`quic_frame_new_cid`](../reference/packets.md#function-quic_frame_new_cid) | — | Open | — |
| [`quic_frame_stream`](../reference/packets.md#function-quic_frame_stream) | — | Open | — |
| [`quic_frames`](../reference/packets.md#function-quic_frames) | — | Open | — |
| [`quic_frames_out`](../reference/packets.md#function-quic_frames_out) | — | Open | — |
| [`quic_initial_install`](../reference/packets.md#function-quic_initial_install) | — | Open | — |
| [`quic_may_elicit`](../reference/packets.md#function-quic_may_elicit) | Partial | Recheck required | [Notes](quic-may-elicit.md) |
| [`quic_on_crypto`](../reference/packets.md#function-quic_on_crypto) | — | Open | — |
| [`quic_on_datagram`](../reference/packets.md#function-quic_on_datagram) | — | Open | — |
| [`quic_on_retry`](../reference/packets.md#function-quic_on_retry) | — | Open | — |
| [`quic_on_vn`](../reference/packets.md#function-quic_on_vn) | 7/7 | Replayed | [Notes](quic-on-vn.md) |
| [`quic_packet_build`](../reference/packets.md#function-quic_packet_build) | — | Open | — |
| [`quic_packet_finish`](../reference/packets.md#function-quic_packet_finish) | — | Open | — |
| [`quic_packet_in`](../reference/packets.md#function-quic_packet_in) | — | Open | — |
| [`quic_send_vn`](../reference/packets.md#function-quic_send_vn) | — | Open | — |
| [`quic_stream_frame`](../reference/packets.md#function-quic_stream_frame) | — | Open | — |
| [`quic_stream_out`](../reference/packets.md#function-quic_stream_out) | — | Open | — |
| [`quic_stream_read`](../reference/packets.md#function-quic_stream_read) | 7/7 | Replayed | [Notes](quic-stream-read.md) |
| [`quic_stream_ref`](../reference/packets.md#function-quic_stream_ref) | 7/7 | Replayed | [Notes](quic-stream-ref.md) |
| [`quic_try_open`](../reference/packets.md#function-quic_try_open) | — | Open | — |
| [`quic_v2`](../reference/packets.md#function-quic_v2) | Partial | Recheck required | [Notes](quic-v2.md) |
| [`quic_v3`](../reference/packets.md#function-quic_v3) | — | Open | — |
| [`quic_vput`](../reference/packets.md#function-quic_vput) | 7/7 | Replayed | [Notes](quic-vput.md) |

## Recovery

| Function | Replayed profiles | Development status | Evidence |
|---|---:|---|---|
| [`quic_cc_acked`](../reference/recovery.md#function-quic_cc_acked) | 7/7 | Replayed | — |
| [`quic_cc_lost`](../reference/recovery.md#function-quic_cc_lost) | 7/7 | Replayed | — |
| [`quic_crypto_unacked`](../reference/recovery.md#function-quic_crypto_unacked) | 7/7 | Replayed | [Notes](quic-crypto-unacked.md) |
| [`quic_detect_loss`](../reference/recovery.md#function-quic_detect_loss) | Partial | Recheck required | — |
| [`quic_drop_space_records`](../reference/recovery.md#function-quic_drop_space_records) | Partial | In progress | — |
| [`quic_history_reserve`](../reference/recovery.md#function-quic_history_reserve) | — | Open | — |
| [`quic_on_ack`](../reference/recovery.md#function-quic_on_ack) | — | Open | [Notes](quic-on-ack.md) |
| [`quic_on_loss_timer`](../reference/recovery.md#function-quic_on_loss_timer) | — | Open | — |
| [`quic_persistent_congestion`](../reference/recovery.md#function-quic_persistent_congestion) | 7/7 | Replayed | — |
| [`quic_range_insert`](../reference/recovery.md#function-quic_range_insert) | 7/7 | Replayed | [Notes](quic-range-insert.md) |
| [`quic_range_remove`](../reference/recovery.md#function-quic_range_remove) | 7/7 | Replayed | [Notes](quic-range-remove.md) |
| [`quic_record_at`](../reference/recovery.md#function-quic_record_at) | 7/7 | Replayed | [Notes](quic-record-at.md) |
| [`quic_record_gone`](../reference/recovery.md#function-quic_record_gone) | — | Open | — |
| [`quic_record_sent`](../reference/recovery.md#function-quic_record_sent) | — | Open | — |
| [`quic_recv_pn`](../reference/recovery.md#function-quic_recv_pn) | 7/7 | Replayed | [Notes](quic-recv-pn.md) |
| [`quic_ref_acked`](../reference/recovery.md#function-quic_ref_acked) | — | Open | — |
| [`quic_ref_lost`](../reference/recovery.md#function-quic_ref_lost) | — | Open | — |
| [`quic_ref_stream`](../reference/recovery.md#function-quic_ref_stream) | 7/7 | Replayed | [Notes](quic-ref-stream.md) |
| [`quic_ring_free`](../reference/recovery.md#function-quic_ring_free) | 7/7 | Replayed | [Notes](quic-ring-free.md) |
| [`quic_ring_tidy`](../reference/recovery.md#function-quic_ring_tidy) | 7/7 | Replayed | [Notes](quic-ring-tidy.md) |
| [`quic_rtt_sample`](../reference/recovery.md#function-quic_rtt_sample) | 7/7 | Replayed | [Notes](quic-rtt-sample.md) |
| [`quic_set_loss_timer`](../reference/recovery.md#function-quic_set_loss_timer) | Partial | Recheck required | [Notes](quic-set-loss-timer.md) |

## Shell

| Function | Replayed profiles | Development status | Evidence |
|---|---:|---|---|
| [`quic_shell_address`](../reference/shell.md#function-quic_shell_address) | — | Open | — |
| [`quic_shell_bind`](../reference/shell.md#function-quic_shell_bind) | — | Open | — |
| [`quic_shell_clock`](../reference/shell.md#function-quic_shell_clock) | — | Open | — |
| [`quic_shell_close`](../reference/shell.md#function-quic_shell_close) | — | Open | — |
| [`quic_shell_fcntl`](../reference/shell.md#function-quic_shell_fcntl) | — | Open | — |
| [`quic_shell_init`](../reference/shell.md#function-quic_shell_init) | — | Open | — |
| [`quic_shell_no_connreset`](../reference/shell.md#function-quic_shell_no_connreset) | — | Open | — |
| [`quic_shell_now`](../reference/shell.md#function-quic_shell_now) | — | Open | — |
| [`quic_shell_receive`](../reference/shell.md#function-quic_shell_receive) | — | Open | — |
| [`quic_shell_send`](../reference/shell.md#function-quic_shell_send) | — | Open | — |
| [`quic_shell_sockaddr`](../reference/shell.md#function-quic_shell_sockaddr) | Partial | Recheck required | — |
| [`quic_shell_wait`](../reference/shell.md#function-quic_shell_wait) | — | Open | — |
| [`quic_shell_wsa_start`](../reference/shell.md#function-quic_shell_wsa_start) | — | Open | — |

## Streams

| Function | Replayed profiles | Development status | Evidence |
|---|---:|---|---|
| [`quic_assign_ids`](../reference/streams.md#function-quic_assign_ids) | 7/7 | Replayed | [Notes](quic-assign-ids.md) |
| [`quic_on_max_stream_data`](../reference/streams.md#function-quic_on_max_stream_data) | — | Open | — |
| [`quic_on_open_stream`](../reference/streams.md#function-quic_on_open_stream) | — | Open | — |
| [`quic_on_reset_stream`](../reference/streams.md#function-quic_on_reset_stream) | — | Open | — |
| [`quic_on_stop_sending`](../reference/streams.md#function-quic_on_stop_sending) | — | Open | — |
| [`quic_on_stream_close`](../reference/streams.md#function-quic_on_stream_close) | — | Open | — |
| [`quic_on_stream_frame`](../reference/streams.md#function-quic_on_stream_frame) | — | Open | — |
| [`quic_on_stream_reset`](../reference/streams.md#function-quic_on_stream_reset) | — | Open | — |
| [`quic_on_stream_write`](../reference/streams.md#function-quic_on_stream_write) | — | Open | — |
| [`quic_peer_stream`](../reference/streams.md#function-quic_peer_stream) | — | Open | — |
| [`quic_ranges_add`](../reference/streams.md#function-quic_ranges_add) | 6/7 | RV64 pending | [Notes](quic-ranges-add.md) |
| [`quic_ranges_remove`](../reference/streams.md#function-quic_ranges_remove) | 7/7 | Replayed | [Notes](quic-ranges-remove.md) |
| [`quic_rx_limits`](../reference/streams.md#function-quic_rx_limits) | 7/7 | Replayed | [Notes](quic-rx-limits.md) |
| [`quic_segment_add`](../reference/streams.md#function-quic_segment_add) | — | Open | — |
| [`quic_stream_acked`](../reference/streams.md#function-quic_stream_acked) | — | Open | — |
| [`quic_stream_advance`](../reference/streams.md#function-quic_stream_advance) | — | Open | — |
| [`quic_stream_credit`](../reference/streams.md#function-quic_stream_credit) | 7/7 | Replayed | [Notes](quic-stream-credit.md) |
| [`quic_stream_drop`](../reference/streams.md#function-quic_stream_drop) | — | Open | — |
| [`quic_stream_drop_rx`](../reference/streams.md#function-quic_stream_drop_rx) | 3/7 | ARM64 | [Notes](quic-stream-drop-rx.md) |
| [`quic_stream_find`](../reference/streams.md#function-quic_stream_find) | 7/7 | Replayed | — |
| [`quic_stream_free`](../reference/streams.md#function-quic_stream_free) | — | Open | — |
| [`quic_stream_lost`](../reference/streams.md#function-quic_stream_lost) | — | Open | — |
| [`quic_stream_new`](../reference/streams.md#function-quic_stream_new) | — | Open | — |
| [`quic_stream_reset_acked`](../reference/streams.md#function-quic_stream_reset_acked) | 7/7 | Replayed | [Notes](quic-stream-reset-acked.md) |
| [`quic_stream_reset_local`](../reference/streams.md#function-quic_stream_reset_local) | — | Open | — |
| [`quic_stream_tell`](../reference/streams.md#function-quic_stream_tell) | — | Open | — |

## TLS

| Function | Replayed profiles | Development status | Evidence |
|---|---:|---|---|
| [`quic_alpn_libp2p`](../reference/tls.md#function-quic_alpn_libp2p) | 7/7 | Replayed | [Notes](quic-alpn-libp2p.md) |
| [`quic_app_keys`](../reference/tls.md#function-quic_app_keys) | — | Open | — |
| [`quic_append_in`](../reference/tls.md#function-quic_append_in) | 7/7 | Replayed | [Notes](quic-append-in.md) |
| [`quic_cert_message`](../reference/tls.md#function-quic_cert_message) | 7/7 | Replayed | [Notes](quic-cert-message.md) |
| [`quic_cid_is`](../reference/tls.md#function-quic_cid_is) | 7/7 | Replayed | [Notes](quic-cid-is.md) |
| [`quic_client_finish`](../reference/tls.md#function-quic_client_finish) | — | Open | — |
| [`quic_client_hello`](../reference/tls.md#function-quic_client_hello) | — | Open | — |
| [`quic_crx_compact`](../reference/tls.md#function-quic_crx_compact) | 7/7 | Replayed | [Notes](quic-crx-compact.md) |
| [`quic_crypto_out`](../reference/tls.md#function-quic_crypto_out) | — | Open | — |
| [`quic_cv_message`](../reference/tls.md#function-quic_cv_message) | — | Open | — |
| [`quic_cv_put`](../reference/tls.md#function-quic_cv_put) | Partial | Recheck required | — |
| [`quic_derive_secret`](../reference/tls.md#function-quic_derive_secret) | — | Open | — |
| [`quic_fin_message`](../reference/tls.md#function-quic_fin_message) | — | Open | — |
| [`quic_finished_mac`](../reference/tls.md#function-quic_finished_mac) | — | Open | — |
| [`quic_handshake_complete`](../reference/tls.md#function-quic_handshake_complete) | — | Open | — |
| [`quic_handshake_keys`](../reference/tls.md#function-quic_handshake_keys) | — | Open | — |
| [`quic_hkdf_extract`](../reference/tls.md#function-quic_hkdf_extract) | — | Open | — |
| [`quic_install_keys`](../reference/tls.md#function-quic_install_keys) | — | Open | — |
| [`quic_key_share`](../reference/tls.md#function-quic_key_share) | — | Open | — |
| [`quic_key_update`](../reference/tls.md#function-quic_key_update) | — | Open | — |
| [`quic_maybe_key_update`](../reference/tls.md#function-quic_maybe_key_update) | — | Open | — |
| [`quic_message_hash`](../reference/tls.md#function-quic_message_hash) | — | Open | — |
| [`quic_next_rx_keys`](../reference/tls.md#function-quic_next_rx_keys) | — | Open | — |
| [`quic_on_cert`](../reference/tls.md#function-quic_on_cert) | — | Open | — |
| [`quic_on_client_hello`](../reference/tls.md#function-quic_on_client_hello) | — | Open | — |
| [`quic_on_cr`](../reference/tls.md#function-quic_on_cr) | — | Open | — |
| [`quic_on_cv`](../reference/tls.md#function-quic_on_cv) | — | Open | — |
| [`quic_on_ee`](../reference/tls.md#function-quic_on_ee) | — | Open | — |
| [`quic_on_fin`](../reference/tls.md#function-quic_on_fin) | — | Open | — |
| [`quic_on_server_hello`](../reference/tls.md#function-quic_on_server_hello) | — | Open | — |
| [`quic_peer_id_ok`](../reference/tls.md#function-quic_peer_id_ok) | — | Open | — |
| [`quic_phase_start`](../reference/tls.md#function-quic_phase_start) | 7/7 | Replayed | [Notes](quic-phase-start.md) |
| [`quic_rd16`](../reference/tls.md#function-quic_rd16) | 7/7 | Replayed | [Notes](quic-rd16.md) |
| [`quic_rd24`](../reference/tls.md#function-quic_rd24) | 7/7 | Replayed | [Notes](quic-rd24.md) |
| [`quic_rd8`](../reference/tls.md#function-quic_rd8) | 7/7 | Replayed | [Notes](quic-rd8.md) |
| [`quic_server_flight`](../reference/tls.md#function-quic_server_flight) | — | Open | — |
| [`quic_server_hello`](../reference/tls.md#function-quic_server_hello) | — | Open | — |
| [`quic_shared`](../reference/tls.md#function-quic_shared) | — | Open | — |
| [`quic_sigalgs_ok`](../reference/tls.md#function-quic_sigalgs_ok) | 7/7 | Alignment recheck pending | [Notes](quic-sigalgs-ok.md) |
| [`quic_tls_append`](../reference/tls.md#function-quic_tls_append) | 7/7 | Replayed | [Notes](quic-tls-append.md) |
| [`quic_tls_feed`](../reference/tls.md#function-quic_tls_feed) | — | Open | — |
| [`quic_tls_hash`](../reference/tls.md#function-quic_tls_hash) | 7/7 | Conditional on asm-crypto | [x86-64](../../lean/Proofs/QuicTlsHashX86_64Equal.lean) · [ARM64](../../lean/Proofs/QuicTlsHashARM64Equal.lean) · [RV64](../../lean/Proofs/QuicTlsHashRISCV64Equal.lean) |
| [`quic_tls_message`](../reference/tls.md#function-quic_tls_message) | — | Open | — |
| [`quic_tls_start`](../reference/tls.md#function-quic_tls_start) | — | Open | — |
| [`quic_tp_int`](../reference/tls.md#function-quic_tp_int) | Partial | Recheck required | — |
| [`quic_tp_read`](../reference/tls.md#function-quic_tp_read) | — | Open | — |
| [`quic_tp_write`](../reference/tls.md#function-quic_tp_write) | — | Open | — |
