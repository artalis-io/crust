# WebSocket attempt ledger

Every row ended X-cap on both tracks. No graph, checker verdict, full or partial verification, trivial verification or verified premise set was produced. A dash in B means reuse of A. Times sum all distinct attempts in seconds. The function links to the unabridged evidence. Row numbers identify the unchanged [registered properties](../../../tests/ownership_adoption/websocket-server/properties.md).

Order | Row | Function | Class | A refusal | B refusal | Native | Reference | B classes allowed
---:|---:|---|---|---|---|---:|---:|---
1 | 8 | [kl_ws_server_enable_drain](attempts/01-kl_ws_server_enable_drain/) | R | route | call | 1.626 | 4.560 | B1, B2, B3, B4
2 | 1 | [kl_ws_server_config_init](attempts/02-kl_ws_server_config_init/) | O | route | — | 0.294 | 2.022 | —
3 | 2 | [ws_max_message](attempts/03-ws_max_message/) | S | shared result | — | 0.310 | 1.764 | —
4 | 5 | [ws_unmask](attempts/04-ws_unmask/) | B | route | — | 0.290 | 1.953 | —
5 | 6 | [ws_drain_writer](attempts/05-ws_drain_writer/) | I | route | — | 0.312 | 2.065 | —
6 | 9 | [ws_drain_backlog](attempts/06-ws_drain_backlog/) | R | route | size initializer | 1.553 | 3.845 | B1, B2, B3, B4
7 | 7 | [kl_ws_server_peer_cred](attempts/07-kl_ws_server_peer_cred/) | O | shared result | signature | 1.537 | 3.633 | B1, B2, B3, B4
8 | 3 | [ws_max_frame](attempts/08-ws_max_frame/) | S | shared result | — | 0.294 | 1.696 | —
9 | 10 | [ws_send_frame](attempts/09-ws_send_frame/) | B | route | signature | 1.556 | 3.847 | B1, B2, B3, B4, B5, B6, B7
10 | 11 | [kl_ws_server_send_text](attempts/10-kl_ws_server_send_text/) | I | route | formal use | 1.566 | 3.882 | B1, B2, B3, B4, B5, B6, B7
11 | 16 | [kl_ws_server_upgrade](attempts/11-kl_ws_server_upgrade/) | R | route | — | 0.308 | 2.000 | —
12 | 17 | [ws_deliver_message](attempts/12-ws_deliver_message/) | O | route | scalar initializer | 1.564 | 3.938 | B1, B2, B3, B4
13 | 4 | [ws_close_timeout](attempts/13-ws_close_timeout/) | S | shared result | — | 0.299 | 1.618 | —
14 | 14 | [kl_ws_server_close](attempts/14-kl_ws_server_close/) | B | route | signature | 1.548 | 3.847 | B1, B2, B3, B4, B5, B6, B7
15 | 12 | [kl_ws_server_send_binary](attempts/15-kl_ws_server_send_binary/) | I | route | formal use | 1.563 | 3.840 | B1, B2, B3, B4, B5, B6, B7
16 | 18 | [ws_msg_grow](attempts/16-ws_msg_grow/) | R | comparison | — | 1.250 | 1.910 | B2
17 | 24 | [kl_ws_server_drain_pending](attempts/17-kl_ws_server_drain_pending/) | O | shared result | — | 0.309 | 1.686 | —
18 | 27 | [kl_ws_server_check_close_timeout](attempts/18-kl_ws_server_check_close_timeout/) | S | shared result | — | 0.314 | 1.618 | —
19 | 15 | [connection_has_upgrade](attempts/19-connection_has_upgrade/) | B | shared result | — | 0.291 | 1.579 | —
20 | 13 | [kl_ws_server_send_ping](attempts/20-kl_ws_server_send_ping/) | I | route | formal use | 1.550 | 3.881 | B1, B2, B3, B4, B5, B6, B7
21 | 21 | [kl_ws_server_on_readable_data](attempts/21-kl_ws_server_on_readable_data/) | R | route | — | 0.291 | 1.965 | —
22 | 30 | [kl_ws_server_auto_ping](attempts/22-kl_ws_server_auto_ping/) | O | route | — | 0.295 | 1.959 | —
23 | 28 | [ws_out_progress](attempts/23-ws_out_progress/) | S | shared result | — | 0.287 | 1.673 | —
24 | 19 | [ws_handle_close](attempts/24-ws_handle_close/) | B | route | formal use | 1.546 | 3.991 | B1, B2, B3, B4, B5, B6, B7
25 | 23 | [kl_ws_server_on_writable](attempts/25-kl_ws_server_on_writable/) | I | route | — | 0.293 | 1.963 | —
26 | 25 | [kl_ws_server_cleanup](attempts/26-kl_ws_server_cleanup/) | R | route | — | 0.291 | 2.017 | —
27 | 33 | [kl_http_server_ws_upgrade](attempts/27-kl_http_server_ws_upgrade/) | O | route | — | 0.296 | 2.025 | —
28 | 29 | [ws_out_pending](attempts/28-ws_out_pending/) | S | shared result | — | 0.292 | 1.662 | —
29 | 20 | [ws_handle_ping](attempts/29-ws_handle_ping/) | B | route | formal use | 1.556 | 3.867 | B1, B2, B3, B4, B5, B6, B7
30 | 26 | [kl_ws_server_drain_close](attempts/30-kl_ws_server_drain_close/) | I | route | — | 0.302 | 1.869 | —
31 | 22 | [kl_ws_server_on_readable](attempts/31-kl_ws_server_on_readable/) | B | route | — | 0.313 | 1.932 | —
32 | 31 | [kl_ws_server_hooks_install](attempts/32-kl_ws_server_hooks_install/) | I | void frame | — | 0.294 | 1.719 | —
33 | 32 | [ws_route_not_upgraded](attempts/33-ws_route_not_upgraded/) | I | route | — | 0.292 | 1.950 | —

The [full ledger](results.json) includes exact first and full reasons, both route measurements, source lines, gate evidence, permitted versus offered premises, diagnostics and effort estimates. See the [analysis](../../../docs/production/websocket-generality-results.md) for the diagnostic convention and limitations.
