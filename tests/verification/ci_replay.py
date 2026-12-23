"""Recheck registered proofs on the linked runners of one CI build.

Run from the independently pinned checkout. Only the reviewed source and
model commits are elaborated. Proposed changes are inputs to byte comparisons.
"""
import argparse
import ast
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REVIEW = HERE.parents[1]
sys.path.insert(0, str(HERE))
import check_put16_baseline as put16
import check_put24_baseline as put24
import check_get24_baseline as get24
import check_rd8_baseline as rd8
import check_rd16_baseline as rd16
import check_rd24_baseline as rd24
import check_vlen_baseline as vlen
import check_vput2_baseline as vput2
import check_ring_free_baseline as ring_free
import check_may_elicit_baseline as admission
import check_space_linked as space
import check_timer_calls as timers
import check_buffer_leaves as buffers
import check_shell_leaves as shell
import check_winsock as winsock
import check_fcntl as fcntl_check
import check_shell_close as close_check
import check_shell_time as time_check
import check_shell_bind as bind_check
import check_nested_calls as nested
import check_tp_read_linked as tp_read
import check_on_ee_linked as on_ee
import check_on_client_hello_linked as on_client_hello
import check_stream_frame_linked as stream_frame
import check_stream_out_linked as stream_out
import check_frames_out_linked as frames_out
import check_stream_tell_linked as stream_tell
import check_conn_tell_linked as conn_tell
import check_on_ack_linked as on_ack
import check_tls_hash_linked as tls_hash
import check_peer_id_ok_linked as peer_id_ok
import check_hkdf_extract_linked as hkdf_extract
import check_expand_label_linked as expand_label
import check_derive_secret_linked as derive_secret
import check_derive_keys_linked as derive_keys
import check_install_keys_linked as install_keys
import check_next_rx_keys_linked as next_rx_keys
import check_app_keys_linked as app_keys
import check_key_update_linked as key_update
import check_initial_install_linked as initial_install
import check_unprotect_linked as unprotect
import check_hp_core_linked as hp_core
import check_initial_keys_linked as initial_keys
import check_initial_derive_linked as initial_derive
import check_on_fin_linked as on_fin
import check_fin_message_linked as fin_message
import check_finished_mac_linked as finished_mac
import check_maybe_key_update_linked as maybe_key_update
import check_handshake_keys_linked as handshake_keys
import check_send_vn_linked as send_vn
import check_random_linked as random_draw
import check_reseed_linked as reseed
import check_message_hash_linked as message_hash
import check_frame_ack_linked as frame_ack
import check_packet_build_linked as packet_build
import check_app_frames_linked as app_frames
import check_connection_transitions as transitions
import check_recv_pn_calls as receiver
import check_elicit_baseline as elicit
import check_stream_reset_acked_baseline as reset_acked
from check_comparison_wrappers import CALLERS as WRAPPERS, check_callee
from ci_registered import certificates, slots, REGISTERED, alpn, check_sites, copy, extract_sites, model_info, nonce, statements, zero
from ci_modules import BINARIES, MODELS, Replay, digest, require

IMAGES = {
    "ShellBind": {
        "arm64": {
            "linux": "58cb14e10b838211711fe656249da792e0db0584d05c65eabc1197f53bc0647d",
            "macos": "69a690dd4a69f7d0c9910e5f24bf01a742a976a79a9943dc7aac322b35f1f653",
            "windows": "9660cd2182febd4bf22aa6d5a6eb03f22c40d480aecab56011c682cf9f798f2e",
        },
        "riscv64": {
            "linux": "c0b0cb6fa57876cc88cdf6ce272fe75b5c40ec51cf2af5a4f68101ab920ff16f",
        },
        "x86_64": {
            "linux": "db8879732fc8bc27c8030f6e801653be8ecdbe1fdf5e6adcde6f5ad3d2fcc3f7",
            "macos": "dd1e151ec6164e4acd4edcdd8f844f13c93f34fb65a252b14dda8efcf1ed9849",
            "windows": "fbd5abbbe6b7e3758581fb46da909e3d39326ef922b729c42434994cadce20ba",
        },
    },
    "ShellReceive": {
        "arm64": {
            "linux": "1b39eca61674e56030594d52eba466ed03b0c437c78a1e412bd05d24a71fd5b7",
            "macos": "0c6f5f5154358b019c5490c091cb321324cb4f80f8a3492646bf3360aa0bf8cf",
            "windows": "760aef6a9125970b086d15a4294c9bfe3084cbfdaaf39f7409d0e51bef8f4cdf",
        },
        "riscv64": {
            "linux": "7b3f856964d029f511623aee5e52ade22a26f732bcfdb16a46fc083c6cd2c94e",
        },
        "x86_64": {
            "linux": "af01e76f10c071790536f278bd0cdb9de1d2da017bf3c1f4cc7507b13ef13a2f",
            "macos": "51a18b3cf80921f20d2d941c750bee96b0cf69dce1c3092fff954761e767a81b",
            "windows": "5591d6b02807fdfc48231a22df60a8beccb42ff9994711eadb91b44aa487b5ba",
        },
    },
    "ShellSend": {
        "arm64": {
            "linux": "cd079fe75cbaa27d6099b510ae50ec9c1f2674ea7660b8bedcd31913ab6f94ef",
            "macos": "6bb36f92ce6006cc15b5aceaab854bf88eb054bd6b303dbc18b5594c538ce486",
            "windows": "286f57e95419332abae6116f15b897880b1fdaa74809cf862a11da1624ed1a30",
        },
        "riscv64": {
            "linux": "0586f6e01e87e6897668462d4ea44b14590915e79295ee06f62fa1821fb8a7f3",
        },
        "x86_64": {
            "linux": "b7a66fb74eea8dd637a3e72d2a414793bee6f95162f356a20c2b06898d981eef",
            "macos": "4a12edf53ab1d9c5b714982ddf9d2d810e3e2dc9c41097f3411a4202e868e036",
            "windows": "a9d4be5239d08543d867a72848478f07ccd09b39a90674c57618f22287342b77",
        },
    },
    "ShellWait": {
        "arm64": {
            "linux": "b6fa604603318deac2d8fcd0e8416be2b498d157806c764f20866caafc78b389",
            "macos": "d4b3d3376856eee7a0d3375ed8f6932cab9783cec2359e3d2d84ecb5849f97c1",
            "windows": "5ea2434965e6ff8a15d3d9733034c62ff518a0d8ca80ab0dcfb5eb0955f1fa42",
        },
        "riscv64": {
            "linux": "1636440b00a17e47f1f3f02ce7536c9a216ab8aadf57490322f672b1626ea47e",
        },
        "x86_64": {
            "linux": "acff92128d5ecdb40e0fb9a9a4a56af8aed8b02df5fc0470491326f1a9610d93",
            "macos": "e09221505ffdc0329c26eb8cbc56d05a06d43d1eb1844d41e453d39e696638ba",
            "windows": "cf3c8549f4e8f8f5c9b2e7cb85172d2408c3d1c2d737bfb906186c3e8b5cbd52",
        },
    },
    "ShellClock": {
        "arm64": {
            "linux": "023fe441fc49eb44158d69a9a50319f0ba6fd47dabf8e1e5cb2d4e50fe1eed73",
            "macos": "f64a562dd37e0b100135e6b75c34e1aeadab70c981ac93037e38818525c6f8b0",
            "windows": "56658320f8e8249db2c00da1d3703a306dfec5dc3ed94dd386bd1daebcdb3d4d",
        },
        "riscv64": {
            "linux": "3354ce49a47ce5ae8f057dfb7773b1fc61f5257ce8a3358c9bde26c1421fbdf5",
        },
        "x86_64": {
            "linux": "2aa6686984bc961378860fbf71b6b395b97b8aa6d183ce9e49813a4e3d7e4f75",
            "macos": "39c4aedb78004e7bb021bef3b878066b873b7d6f2fe9da1832384de93824b1c9",
            "windows": "4249b317a4a5e1db9b4f8979da0120192e0a23564d83a384e2671a9a8249ea84",
        },
    },
    "ShellClose": {
        "arm64": {
            "linux": "aff0aa9f1412bb58247d8613cedc64c8a9ae07362fd261cbb2ef7889e57d5d11",
            "macos": "1d6aa7123975909369d16bf2c4425bca8b75333c4221dd751d49c76c568cbbd1",
            "windows": "817b00f631f17ce4185782228b57f92b5adec6e19aafbd584daeb62ea5ac4c79",
        },
        "riscv64": {
            "linux": "e4d2cce4941db99fada929b8f22d19f4221743bf488ffb4f81328f5607f4123a",
        },
        "x86_64": {
            "linux": "f963b5784bb08095d75db8c919522ed0241c5afdf9b54a11cf5e24a496159291",
            "macos": "1e0e520e8e5121e75737bbb95920aa1ee73cd552979e96cda22cd82cd9ad0d28",
            "windows": "bff50d045cb59b362bd5d7a520ac152bd976e16b913050f5b00e8d60a1037039",
        },
    },
    "ShellFcntl": {
        "arm64": {"macos": "cd78138b8ed36818a13e710728dcfdfdf5c45b44b4cb2f6529bd8ecaaec88fac"},
        "x86_64": {"macos": "dd5b9dfa5625a30450218dab9d9c2059a07af024fe0d34c5e59712e37779e99c"},
    },
    "ShellNow": {
        "arm64": {"windows": "7de66584d5e78424615c65b83cec1724e79f309c15783bacd145a058211de868"},
        "x86_64": {"windows": "3603dcd0e6f9fe1f9697dc52bdae6758eef2a3b19e14c81025e4cad1cde089f7"},
    },
    "ShellNoConnreset": {
        "arm64": {"windows": "4052b9fc4a4ac62666b093f9bcff01d302c9d821cdbff7fc9622e38197452399"},
        "x86_64": {"windows": "ff0d31c5de0dbf17971a56e2abaad0e433449f6a99ade51f8f39f5e70edeb548"},
    },
    "ShellWsaStart": {
        "arm64": {"windows": "9bd333d4072ca4a4ebf5739926e3feb64ca88a220619c7ef3fda32a9a386fd02"},
        "x86_64": {"windows": "a8ef8d138417aac8dc693d37eb27ef568d00d6c691152a04c65062bf66fbdc97"},
    },
    "ShellInit": {
        "arm64": {
            "linux": "57f354dd4d217100032e0aaf08b846d9bf03a31091ea6e119abeea513fe64bc3",
            "macos": "57f354dd4d217100032e0aaf08b846d9bf03a31091ea6e119abeea513fe64bc3",
            "windows": "57f354dd4d217100032e0aaf08b846d9bf03a31091ea6e119abeea513fe64bc3"
        },
        "riscv64": {
            "linux": "e71c71ce574a9617d6bcc36d95e350a0f142c2514bb73de57064169bd15c02ab"
        },
        "x86_64": {
            "linux": "7a4dd790e5f58ceca610e5c3093261b80959a43067cc22a8461b88e06839e82f",
            "macos": "7a4dd790e5f58ceca610e5c3093261b80959a43067cc22a8461b88e06839e82f",
            "windows": "7a4dd790e5f58ceca610e5c3093261b80959a43067cc22a8461b88e06839e82f"
        }
    },
    "ShellAddress": {
        "arm64": {
            "linux": "9e5b380ea99269c85a8a2053c5c6cd081508d4da2afd097e389f1737212ddc16",
            "macos": "519ec0f255634e1c100edd0c33edf060528bfc843dcea6f68cd3fd691d795c18",
            "windows": "b459759e3d0a2814939e851988e39305f0a17c520e8b1f79e68fbe240b073022"
        },
        "riscv64": {
            "linux": "41eade3c1ec01d3d4504eada52892b4aae69707251e75fd9fed942883b8a46d7"
        },
        "x86_64": {
            "linux": "b1e407b99793f3604458eff83abc2ff0dfa8bac6856c328cc4503c91a6351516",
            "macos": "8a14320c497229fe75b67f3645b20cb7f34eff222acc2e2aa8c8af988ed7b6b0",
            "windows": "41a1ab49de3aff6d4fced597df8738d49e96f1b1a7f586978272ea7c2dd05638"
        }
    },
    "ShellSockaddr": {
        "arm64": {
            "linux": "309057b2509c9ff7cdcdca0995298b58ff84d3a12d4ef53abb4d23c043c1d866",
            "macos": "72d28264b4bcfd51aceaea7e74600e28fc52f559647767d2a7ec751adb1db684",
            "windows": "a0a391178b679a79e03a92e2f54be0cfc5c905d7fe4103114557197864486308"
        },
        "riscv64": {
            "linux": "9e3c71cbf2e460a67081520f2aa005498f9d988245a836c2e67462c08259be9e"
        },
        "x86_64": {
            "linux": "db3e9582675f31f740dfd3c332af3ae50bdece817d336011190096203427630e",
            "macos": "02afef7cbf95b45dfa3e217333e95b297d6183292afed0446ef8deb2f29f04da",
            "windows": "a127189e39caa8e420413c411019ca137fd8d319459bed1551ac60f7127193ff"
        }
    },
    "Action": {
        "arm64": "a7d9077fe98140175261d817b8b491f427fedd3c01a0f51fd1131b659be91660",
        "riscv64": "a9671b352bb479804573a8acc4bd8d4e358a720d911b15b2ed749e105bd9700c",
        "x86_64": "e1056601a9f5e381628adda512aed5dcc4189b046c645de4f61889dfb79d7abc"
    },
    "PersistentCongestion": {
        "arm64": "d7a558539bf053cc465fa5a38068961487ede10fb57319594ba941f1eb5a412b",
        "riscv64": "d866f413a72245b0e54ca03e8da796a199ed34748e400cd3d721a35543bb864a",
        "x86_64": "81a4742a750ca77dd37a764456f66627b664c3a40801695150b12eddbb9c4e8b"
    },
    "HeapRoom": {
        "arm64": "b2c1091addd161ebd1ad05a64d615872d8164b094994da9ae8644db88fb4864e",
        "riscv64": "1ba6c12cf9773bfa289f6e1791955ebd1867aac205232f6118b396bdd8f29825",
        "x86_64": "f1c165f3827571a5d60628cf936cda86c413fc86772dfb1f40a092d5f52a5154"
    },
    "WakeAt": {
        "arm64": "deeee5de1faece63340397eb3d9459593d61979c89c53d9f6149ad830adb21a6",
        "riscv64": "2a12a2fb5750c3ece23aad56eea5f922e2f4c0fdbfc51f5aba979fc6528df755",
        "x86_64": "a768f449ae81875c05de89e2eb2e4ff009bc6ac5f6f43c67313b3083c1d51c03"
    },
    "DerSigGet": {
        "arm64": "f02b829141fba6e1e14cce4e7499f89f269052c63674b39c32a5eef8a20393ee",
        "riscv64": "af408825161954896d874bcf24bc9fc9a647b0628e80c2f25a0dd0bec19d7fb5",
        "x86_64": "831cc06c1431bbd0f614ee331f33c6a2b6a49c06fbb7a3078d1b6d46056e6d30"
    },
    "Slot": {
        "arm64": "85b7c5a2adbfb3682f8f863af6587d84016e3f31b78c02df2146b15bf364584d",
        "riscv64": "462a7478b7bf8251374f8fcb641f67aa85a53e8af284ae2a50a38df3acd14ed6",
        "x86_64": "8988529e842191a9b4fc2cbcccf048e57fda2010410de6f0d2f143e40a7e31d4"
    },
    "Conn": {
        "arm64": "a49a4d677a0672b2eb79015f54950f6a1f9bd9694027c614df4776b2353c74f4",
        "riscv64": "afbe4b2eccf8b7704759a4f26d5c3449b0ca4a2cdeb4871c4954537841c2f0de",
        "x86_64": "07f0a806004c227d21a4fa3619576f5430c3870545a9b90a2e9e57e44e5dca78"
    },
    "Stream": {
        "arm64": "70adb44321ed26ffe3f531c3230508d669a8aa7506765c1faef7135ae02cc331",
        "riscv64": "5b2eca3ed83b20b38b49f2d2334d368df5473671dc6d5df885e4e4181aa91721",
        "x86_64": "5188b69a1bce8b97451562a7a78c66106bc8c4e1480046a87669e158c9f6f3a4"
    },
    "ConnDeadline": {
        "arm64": "7c3cbd22a565635d319583fa3a4abede1110a5633dd9e21fd833c311bc7a6b90",
        "riscv64": "b08309185eaf5709ec6a7e74da912bfbed470054a020a3fa504b140907c7927a",
        "x86_64": "429151cbca6a4d465b21ed9b1d1261dddcab4d75104d645c2b0057a1cdd12513"
    },
    "OnClose": {
        "arm64": "5f6a2d7542ae630480b07035a5402d06f29b2588e382928a5cc4192b8869465e",
        "riscv64": "7ac9019d52eb0f41d747f8ae0c2efda09b6cca0b750285fb7d6eb11212f239b1",
        "x86_64": "8d44d035f1c7645b98f458d20023a4d9d43a37fcca350c3d443e9f37a37ead6a"
    },
    "OnStreamReset": {
        "arm64": "d4f5bc65786eb5b2222c1f7b00f639c62aad8ca9eced4d0a283de40c60987901",
        "x86_64": "7e5969b6538a72a70e2e8ab5df50ce1ba79adb9b6a17c1ebab236ca5099a1530",
        "riscv64": "edb1eb6f115a1e11c29f30bf4740ea716d1066e5b30bfbc0d8a340d261c6531f"
    },
    "OnStreamClose": {
        "arm64": "f337d93cf207f8f03cfaf1b9f5fe0b54468073efa89f5e505248506937f02820",
        "riscv64": "8215b93fc3654599b3669fead3611ac3ea689293cd18dfecdafd000ef8d6c7d3",
        "x86_64": "f9cc08fdf0a1d4df9f3f01fb29edea8a17a86e1be0b6a41f472b767d8b37345b"
    },
    "StreamLost": {
        "arm64": "60856bed847509e6a448591ca43adf31935ab677a800e1e28b435a83cbbfafb0",
        "riscv64": "b094e47666f1f29083da3bd053bda491fa03f351360cc8f0f13d996a2f1ab489",
        "x86_64": "ce822ea6263521c56e686d74f645facfb0a4c2987dd68f15de83e290ff86de52"
    },
    "HistoryReserve": {
        "arm64": "d228686110b6d3b93d7f90a67a149613eeda1399901783ebb3dee4f7d5cb7167",
        "riscv64": "17e0313ec5f70706c937f2a0eff6ea4b355209b11dcfe1aa9f250e17cdc95ae3",
        "x86_64": "ef609b29f27808b3673efc66e14dab4cf1191b4cfdd2d61ea08fac77458dc498"
    },
    "DropSpaceRecords": {
        "arm64": "2aba6e811c4ac7072e3409f53e6f74ade7b9b48cf475db03430a6d0e26ca218d",
        "riscv64": "14da6c27c2d03564639ea76ff6dff7911611a15c2635091cfb67b91539a9c36a",
        "x86_64": "3126f802e5a404ed50b91570bc8c84687c3a4cef16a89a07d2cab92a854874b5"
    },
    "CheckEvent": {
        "arm64": "5659500100e247a48386a5ad06b6d1bf31111e353488b00264f87a49a199b754",
        "riscv64": "4c58b0a46ac6d0cc35509b73c48b79225accfcea3747c4f04ba398f7292ebda8",
        "x86_64": "f2515e82f276f1ec2e999ff95c74680d01e602466cba86dd50fb7d717aeb6c33"
    },
    "V3": {
        "arm64": "a0c62bb3126d5bfcc40f28703ac1c6a6739ccba3dacf14a5d99ba5d4e0cac28b",
        "riscv64": "3fac221b41514d70ffea154cf1309765cb0dc485f2e6baa762323f2ca629de18",
        "x86_64": "d3353185194b7a9a8cfa454d99eafadfb24dcc4d4bebb5308fd43cd73ab95e78"
    },
    "V2": {
        "arm64": "46bfe8701e7cdf3b1d185a7fe85974e46e71f9754f0ed0a841aeb654c36e6b7f",
        "riscv64": "880b573a8cfbf1118ecc5191ad0c34a666fdc44ce1733777bbd142f90d4d0d91",
        "x86_64": "a204865e6b686d4e4da43207a37309cbd341d16eda779b59f991622576d00782"
    },
    "TPInt": {
        "riscv64": "16669b60dc32f6951aa1081b3c1ac4d4f577b69d3bb4b0914582f7d4bdd43466",
        "arm64": "9e6e8314abfe321b754aeaa7b5083005455181eba9ee7efc18bc85a2bb4ccd5e",
        "x86_64": "87c7974102497d82fcd3f5081a412e944d519e1647fde76efe5a4b8bd8defcba"
    },
    "SetLossTimer": {
        "x86_64": "c69abdbf7994889d4f4d3c477f46a6f63123d9e3f33abe074770ba7b9c605e6a",
        "riscv64": "e204b07229fdcdd819da3af945129d2a3384cb79a509a9c9c9ed89ea7b951f33",
        "arm64": "699c6743025d64e9d0dabd7d6e9fcc037e2e34fccd478784927ba7bf2d372a53"
    },
    "StateSize": {
        "arm64": "f874e91183bca8660151eb0872a3a6cd3aa48a95398db995dc798e51454f6b01",
        "riscv64": "d4e9d42c79ed5a37d6d63e188e378110a54c247a4041f5ebb1bbc0022bc18d4d",
        "x86_64": "177f81f2478f313a7b3843f7dde19ed583295bcc6448541ca18826a7796c5781"
    },
    "Layout": {
        "arm64": "1dda80a17556f41ea723baedb94df1f705b7b63d3eeb5ad89091093a8baf8942",
        "riscv64": "833d51afc9b23a5ae4077019d40d721c9e3c7e0d38fe9377fdf2ee8fd1d3010f",
        "x86_64": "5e6c0727450f18bb862a9fc0b73168d6ee9cec47ac94a88766bea68c8b24e6dd"
    },
    "RangesAdd": {
        "arm64": "051ae23d5b7cc3503c2e4e8bb7c792379957839e6134be1a91074f9ffba5d6be",
        "riscv64": "9a9bd70c455720b9a98f7fc7a8024c2c0fbbe20b2e8d09f4b3bd22e17e9a1562",
        "x86_64": "8453124f4325ef4374f58ec142c32da45a7475b7638aa724e126568f6728545f"
    },
    "RingTidy": {
        "arm64": "b289c75b6b1071a33cbe22b0cc732cee6b9a318004f69506668bca873e40b471",
        "riscv64": "1fa93899270d59d705eaa5de3f74b5389e35170f419f97230f74091f4004d83f",
        "x86_64": "a251c4cf05d0e9cac934fd88c179b91f360acdd1e1ccbb3efb1285fe5f69fbff"
    },
    "DerSigPut": {
        "arm64": "cecf43ab3e884991cda03597c60475713434dcb169834cab59e281f0c4f9209d",
        "riscv64": "80b533cc95b8968335a10b80322fa556ed617aa7ea14403afcb233d4b9b524b8",
        "x86_64": "c894acff2992c38b44cb156db974114d610ece27550ecc0dc3436af2a289b0fd"
    },
    "StreamHandle": {
        "arm64": "2d65c772e7c6297ea97666ee54fe45a093da09095d85b9b95649421c67844626",
        "riscv64": "d2af36b2f5665aa9fa6be1abb1505e4f363a641085ec64132a2c6c37fc4973ed",
        "x86_64": "30cac46de3101de70fddf170d148e225657172559626b00ab015ed155f6b6715"
    },
    "AppendIn": {
        "arm64": "799d81290a4b5c1fdcc6af71e3cfc7f25845d08346887c328ee3954e5d9e8d32",
        "riscv64": "7395f5623a937c08ff5b48f8aa182c3ffbdcaadc6af5d1ed2d3e18116f05c329",
        "x86_64": "80ca5bdd0796dffe8af26ed2053db6c5df3df86ff463e03e08cb09052a7d6d98"
    },
    "CvPut": {
        "arm64": "dbd15124757825ce70a43cd01ddb6cd46fbd8264a87e1cd8ce8a7098dfe2cdd1",
        "riscv64": "bd07da881878b6d696a3d6f1645ef72ce4ba6ca74897874e89b46d183e325240",
        "x86_64": "8f1b74e346d743ba633e35cca6b0cccf1b9da18007a8224e23c2cc330942c9f8"
    },
    "CertMessage": {
        "arm64": "e6d29723a16d73449c1c0bb66c279bc45df3e315557f0437dbf33be732b60aab",
        "riscv64": "a66cfc8876a4b975edddce59917406957e28502050a39d1b051c25a035e67b45",
        "x86_64": "3bb3abc65b681424238cd0fbde04ed33484157f61a52c18604384e265127c016"
    },
    "ConnFindODCID": {
        "arm64": "173f68fbe16d4ae106313ef742634d9859a1883e026cc4f12c06b589dc1bfaa1",
        "riscv64": "66fcdf079320e211a95cd4108ecaa32234e221230ebdc755b1673a5e1ec7b8f1",
        "x86_64": "b4402791cb3f8c0699a2ff40ead29c01add3eeb47ec96aa9edbd18a57f9e35d1"
    },
    "ConnFind": {
        "arm64": "d78ff6ace7f58b8319f7d77f4056f600da258c393312a15100b82f6d86873110",
        "riscv64": "8693080d213bc8df043d50f36c0641c42377ad2c92622045914c2f617e0e984d",
        "x86_64": "7bb400a23c1f93f4c99c55308554b53d4312c15769d60ea5d58e393694308e39"
    },
    "CrxCompact": {
        "arm64": "82b937ad2813798a44bf9b3ca80501cd8899580a591f417535fb8169c9cb584f",
        "riscv64": "3c126ce170d15390fcd6fa6c8777927fcbe41e027e8c888cd263c1c386a0afb5",
        "x86_64": "89d337750f4a6f5a329f29075ed096124ba5e11baee5382d3dcbe259913f684f"
    },
    "StreamResetLocal": {
        "arm64": "dc3d6e3b25b092f06c3e7cfe2d85856ca298b172b70d75f797551b7dae621cf4",
        "riscv64": "e9e7c96c19b5cefae4d2d5f9bca53412493ec1ee33eed20f6ac6e0f79878bd0d",
        "x86_64": "3331a3b187d1c98b865ba60b214006333a7ba6419ecdb54b03f83db3942b602c"
    },
    "Confirm": {
        "arm64": "5c6f50d5a9f1d3b1dc8ba413ee38d7891995513eb58a632e2522b5de85f18c96",
        "riscv64": "c512040357de8ae3a4ae69ffc10861a3bac4a6434100b5c8f6a27651e73dc69e",
        "x86_64": "d7f5c149d886fd805e8053a25c1bdc457f3816dd65cb050023f9ec125f942da4"
    },
    "HandshakeComplete": {
        "arm64": "ef20c78f1cf104033350771c9eaec56d7e0f92a1d89c5bd8e15b4ed9399c6f2e",
        "riscv64": "56d41ebb8c9f1e8912787a55d0c5093e893eae39488a7d67e47c617d7a32eebe",
        "x86_64": "532cc076a596d82c994f731587223a57b06343b560af8d630e5b240b3dec8786"
    },
    "DiscardSpace": {
        "arm64": "4044afc0570a308dcf36ea0d994184908f939dddd87ac256fec3d97671bcc924",
        "riscv64": "320f6404528e8dacbfdb58fde2e4b5acc24e0add74e9c768e1b1ab0238510133",
        "x86_64": "10143615b0bcf51f7fe869b427236ddbce0f98dd326e6c64bd068f32fca1a8be"
    },
    "DetectLoss": {
        "arm64": "f1e8bb15f2584b0a04de47b273841f963b3b1b9288ecd06765396333c7e8c0e5",
        "x86_64": "41cbff978fa08a0fb008c48e4354b60fb99531404a6a47bfde1d56360493d87f",
        "riscv64": "cea097c31adaa83097cfdba694c3231c0e16770f96c17a3bf917f702fd974e02"
    },
    "RecordGone": {
        "arm64": "15afb5609ecff9b5afd3cd0db0e468b1ae7bc63568689b5384cde8c80fccf90f",
        "x86_64": "4be121bc5e6d0ecd4127a6717485ba43ff53a14b019e8e7fe4ea3e425b8284c9",
        "riscv64": "c30185f6be932f4fd6e37f6f71778fd2e9588e7d220c9b015c0172df00e3930c"
    },
    "RefLost": {
        "arm64": "a677512de5ba545a1b051a2b2e5cadb5aec717f01e2c8658cfea0bd1022f7b36",
        "x86_64": "b3dd1ec7112c7da8d7d5753e38a7b5a02b342518ac86ae2c554d3ecb482e0a88",
        "riscv64": "9545d8df52645b58a6165d4a71113fb52f07549e672f22ef24fb47eaf5aab9cd"
    },
    "RefAcked": {
        "arm64": "b4d1bb40840392857774f398ce3c272e306c9d786dc35b218a6e394044b66450",
        "x86_64": "243a5d95f34011f9ee11272c780d0c09ec085c8739577e652d339004e9693aad",
        "riscv64": "b299c5c83230f1dc0737815a589af7cba6bca2cf20077505b54da77632517a95"
    },
    "StreamAcked": {
        "arm64": "5f403037b4fce404a37a5171b56610dcf4a875bccd62f49358bd38cb43e9b44b",
        "x86_64": "a96f73cccc674f44afea39f46515ab7ce5e4a44164588bbd04b88b3ccb800555",
        "riscv64": "5b129d2c83a99516b5fa9a1684bd311830f9cf691ace5adfef3d16d6b5a3a1f7"
    },
    "StreamAdvance": {
        "arm64": "97ab47d2e06b048f740f721c61da7877221a91f34a4ba5c1af7ed4f88edb7510",
        "x86_64": "9e8eb493d0a0738eb38d6b87b9d0ab8fec39e9c72871924d92ae67ead00ce46a",
        "riscv64": "3790d19fc4b38203ba0337973442918ca64daa908e26a9d77c2248e40147eed9"
    },
    "ConnFree": {
        "arm64": "facf229bc921e922890c858e01fdd7219640e241b60382d9d83c07ca607a9c89",
        "riscv64": "77df849cba69caa0cb3a7f7eff1601e1ea726cb69c79bd02d14fc1bc5af8798f",
        "x86_64": "0d8276e98664e41a13c535a9fe2c2c58fa833fbe97149b0e1f4d2ff1a1dfa00b"
    },
    "OnStreamWrite": {
        "arm64": "29da65731adb24b32484b4aa0d11fbd7a84d0f2c4e4e01683dc173d27fea6def",
        "riscv64": "578a549c518de95b4dd328af7a872dd597c42a2d70a829a149aff55984a324da",
        "x86_64": "daa2db7bfdce33a33eb0e5f66413f82ed6c1c602bd2c20f69eedcd07071233e4"
    },
    "RecordSent": {
        "arm64": "c5760cd6bf74f1c0508cfd8435c4d1d0f344b154a9702f0fd13c677ca75788a4",
        "riscv64": "58e79c335681043ddbe1fa9ae2fdd5716eedb2399b4f496da7a58b7ddab30906",
        "x86_64": "9237f5af10f003000d146a289aa6e8da0070b76a59cc072184df2c34fdea4644"
    },
    "FrameClose": {
        "arm64": "7fc689b4c00589df88f22665cbd941bb8ba925cc806dfb906c6163fdb07219f8",
        "riscv64": "7b1519bade5ddfef4301b8587723943946da4d48a70325f0daf4879f959ec7e0",
        "x86_64": "1e29f445a17c0e10c18336c73a56815938c7d3363f548a543e1d65da517c8d1f"
    },
    "FrameStream": {
        "arm64": "b52aa29b94e3733046a1486ecd6c60dd65efad7de58fae2e32b6bfe2f4f04293",
        "riscv64": "dd544579c71d65941446311786d7d6978d8d68af0e16d02a90e67dd52ef8d1b9",
        "x86_64": "b64e0fdcd1241a53c52049bbb3cd27c7cdda0fb57365bbe9cfd3caffec9ae97c"
    },
    "OnStreamFrame": {
        "arm64": "9f270ecc9b82fcde31fe6e616ca9de417dd31fc34d6577c187dbcd0860e04299",
        "riscv64": "b071e308ed936c9e80ecfb0ac1542b7a50d23def836dd5224b1e56703931757b",
        "x86_64": "654019545071bd748f8e5404c1c819a91f617f5a3af067c6aa1e51d8040753fe"
    },
    "SegmentAdd": {
        "arm64": "81eae6f4b528d7d7e8e80c9aefe07c81d42313a821d6caa0602b872a4d3aa0fa",
        "riscv64": "f0f1cce98c033538851bbfbeb4d0214b77a1b2785ee8386bd2a005940f169c6f",
        "x86_64": "6491a34053ff3f3bd55c92d764f988a295446c854271ba85d7a0280a77f62cee"
    },
    "CertExts": {
        "arm64": "6de6e6f56d25e98f0447609a82bee4eeb7f892f266b0438fdb21bbafc006ba73",
        "riscv64": "ae7b83f793f2a29f83ae39d5cd6cc794a4e5f307742c9d2a4ffc62bdcf256d87",
        "x86_64": "a1c4bd830f3510c34d702193dcbfd93c69caab6cf0877030ce75778c846f13e8"
    },
    "DerTime": {
        "arm64": "f0e5d101734030b2ee8287e54825b602d9962f0f1459dc1148a888890813f938",
        "riscv64": "9bb341cfbda52fd0ca5178e67ce86cb21f6d15f81c2702ac38331b9043faea5b",
        "x86_64": "f49aba39eedaeb76be5b681d26b4c965a7488d45f13e3dac17df2ee9f9f91d56"
    },
    "OnResetStream": {
        "arm64": "40ef3b1c23c4d732186bc3923362f3a609a478fe910dc036adc38955c747aae1",
        "riscv64": "29408e2e4bfb84efabd7f9ec075e8629ff92badd50bcd0079041f009f5d7e42f",
        "x86_64": "e4224a1732fde225a94ef0060de86a3fe788dc7ca7042a3e7a3c3dba179d76cb"
    },
    "OnStopSending": {
        "arm64": "111c32445b054a6267fe193fc364d927a10c9aed6d9d10c4c4bd6d471e6c3c38",
        "riscv64": "97dc394a07f247abf323d513c709bdaca794473f324b47692403eda82bcf13d0",
        "x86_64": "72296f4c57ad03c46148ab9f89d621dff84e3b54bd8b642b422cc283829e5de5"
    },
    "OnMaxStreamData": {
        "arm64": "f50481b7f052d77a6fd2b8dbb17a4f995599164414df34ba193554919c22a1d3",
        "riscv64": "24c60a22ff8c6ec38b7c2efa0472a6b1a0ac5910bce77bef317841b8d66dfe6d",
        "x86_64": "da3994f82360db2e280067ee0977d0276c88f8ae83d44d1c13b02fa38a4140b5"
    },
    "PeerStream": {
        "arm64": "9fce4c0ba07c976121d050c49e0a514f766e8a899dc0013ef64de6d01cb665ac",
        "riscv64": "550ce5c7aaf8ee02828d18c094fa6868787dc92df7d93d579a000735926ce8c6",
        "x86_64": "b157fa8ea12ff0713228b758a251af542aa44eba0e7954ca2255ee71cfcfce81"
    },
    "OnOpenStream": {
        "arm64": "8937e494020ffa9ae8701588b813639c8bd62edcfa14df1cf63974c0df4d8204",
        "riscv64": "444bf8367ce6c0a70e4a28ec018a7123e2746d23ad934f908091b169e97cb6a9",
        "x86_64": "180789445a668193ee6b90518328a183de6c4f2cfe53dc3c94435e4ab2e65c09"
    },
    "StreamNew": {
        "arm64": "efcad31c6f53249c50361a2fca174108d2e901437ba596c909bb9de12c3cbe86",
        "riscv64": "4ac2460d3d2194ee56c798c833fd15ea5a4f1756e8309dee5866662139254e90",
        "x86_64": "22c83e32a90f91dc61d715d42cb341bf087d711841517b4af7a1e9966cafa229"
    },
    "StreamFree": {
        "arm64": "bc7c83264fa0e35215fa6f7a1c322e7d22afc8e66117a89b24b7e0faa96a9bb1",
        "riscv64": "7461b0e0a84523f0744a72f52bc306f31380a9b418ed74c0036041a2ba869613",
        "x86_64": "704af71469022c082c73e27cb4eea41eacb59bf83cff0a5fceefdaf62d7786a2"
    },
    "StreamDrop": {
        "arm64": "d57df63315c9ff9331ffc64374676d4c4075f25dfe16125399e839f99cc60f38",
        "riscv64": "a67b66451b91fa58c7eacc1439a89d27d90a217628bb76e49f06f8a492c12628",
        "x86_64": "2806b1991ff0adbb14dc1e0219e64c520c180015fec1faaedd8a272a43c65a81"
    },
    "StreamDropRx": {
        "arm64": "e6fb21d86a6d1ad9144fe803cca6c45b2139aa07f5c1213f116b6013a71aa4e9",
        "riscv64": "7ec86a860bc16dac779d641e6e4f5e3f3ce9d496c455d40decf013a6310e89ce",
        "x86_64": "e404bffc3cf189954711ef2825b6d133f70b6f16f9f7ba55336970b5232b6622"
    },
    "HeapAlloc": {
        "arm64": "05cc9637c266a9644e2988ab6e8eccb608cc73bcc75ff5078314fc4894be71a0",
        "riscv64": "05bff68a0fff8a2bc304df378f7812a9d2a64e6aaf5651acaf276ceb17645cb1",
        "x86_64": "5bdddcaed8b01a91f139829a40c9aca697d0bc57d781bc135349c48e81bee14a"
    },
    "HeapFree": {
        "arm64": "2b7ae0bbe6c94d07a608ea02c91b8e61aee56123656e8a73729e4a8688613934",
        "riscv64": "af04aec9df06a9c69a18cd3f2b0d6e8449be26283a84502b8a30e12ada1b9ba9",
        "x86_64": "cdc2c1d5f9f35385ceea7fa35601bf1a314d4ff431f41bab73af968d3e3257f5"
    },
    "OnVN": {
        "arm64": "141aa944b354f8236d80fc5b27339ffab968170f3e798e5da45f02356ee2fb4f",
        "riscv64": "1a289f68dcec5720031971438a76b56029258451d9af516d08d614a6daca1694",
        "x86_64": "d175545226e6d8699781b0fbbea2b2a72e51b42a3fa1d618e7a2f2889257a167"
    },
    "StreamRead": {
        "arm64": "d23ad3aa614e4b79251cc5d10b73137c1c5c775cf7edff88ecf53ca5537566a0",
        "riscv64": "b34a1d9d43abe8b522ccd5eb41ba60bb44c7098b03ca08f7c2e5fbb1ff818e1e",
        "x86_64": "560e6a25821d26202c3ae1e1317f1e61ffa70dc41a94ac3810e4dbee852e1528"
    },
    "TlsAppend": {
        "arm64": "181f13d4ef4617b2d9b7952c0a96d74fd608366aeadf43bf9d72ed3d7dbabe80",
        "riscv64": "e8f1b4356186502f4b9ebdc44cb2d21671805fe221f53f51dec853dcc0ce6aa9",
        "x86_64": "57004dce0483d163778a01194e2c5711b3bb27af940017c554baf50363168eb5"
    },
    "AssignIDs": {
        "arm64": "d3949e26f4a0774b9c9c714b263db6628b84987f347158829c413d60e6eb32bb",
        "riscv64": "d43c13a440ab9e3b8766a0e0df8a821bdb414d05298515d17399052d11d90468",
        "x86_64": "08ff0739ec4a2c8a14c2cc48c9dd83207acab7b48e438b26150fcfd8415d7096"
    },
    "CheckAddr": {
        "arm64": "89d05ed6eed5304cb855bfc32e12ae1362c589850a7702a817a28a4141436292",
        "riscv64": "8962e7ad08b35fb2a11cbbbba896c09aa9cacd0bcf84d9b3954d9c0c47c614dc",
        "x86_64": "ee70df0150a48838b969c50a8b9b2eb5f924dd1939944d5f09150db16ac279dd"
    },
    "CidPut": {
        "arm64": "d586c492c6b4f952dd441b1fc4e3bd3626e113b38021b9b1169080b4a28bb087",
        "riscv64": "e711d1a7f67acbf8642704919dc342d65a7e713730e2ad6d9e0189dc4734c151",
        "x86_64": "c9d3d896da928c36c8c850e55da9aeebd2910cb47266e35d84a4153d9cc2fad8"
    },
    "CryptoUnacked": {
        "arm64": "b8aae5e5406b59e2efc126eaef1ba1a7b2afbea5ec30b278270fb922be6f2beb",
        "riscv64": "29ddfa5d87cc0d31ac0b895a17e2801c05a4f162a483cad4c9eda871af56aa9f",
        "x86_64": "cdb332de47178146786bf54a6c084dd476e6cc3d593b96c4b8ad315a8d335139"
    },
    "Room": {
        "arm64": "9b583eeb08fdb1373b1e4976b952bfd1dfc6ed858f2e504e95207295690f558b",
        "riscv64": "f6be5f6e8242521b6cff1d93857202bb7640391f06b4bf4049f9e235ae445afa",
        "x86_64": "2191b315ee0c74f19d4827b018f316a71a38248c0716b2b25766249b121575a0"
    },
    "RxLimits": {
        "arm64": "630d0470bb2ca0e8b5b1ad87b6fd7ade7e8c8ec8f703452b988b5a7b600e69cd",
        "riscv64": "c21d6698dcb339931ed6f76646f73a829a17716311c44b9e61506fc51078790e",
        "x86_64": "17f9c78387067400556a70fdf3335e02d2ab229150371406ba220faf48377da6"
    },
    "StreamCredit": {
        "arm64": "05e6ccb3768b886c4b3cfcd899999199e5dad96abfaaf78d3b8ee79d6be454ac",
        "riscv64": "1f73a16b91e27adc1776d43fdf00103a4b58a551bd2a36e621dd0d9e44debdaf",
        "x86_64": "e67edd5c56c99d4c3b753b46793dfd95e724dcfa0804fef1a76386bc4291f056"
    },
    "StreamFind": {
        "arm64": "25f5135a69ef6773f538d6946679b64a83ad40bd0a0db3d2a41dcf991ec81d97",
        "riscv64": "cc3a0ac12efaff0c9b1e5d8a18859033c72b124d108cfcd1bf65f0af04e06352",
        "x86_64": "61f2533340a2f6b38f9f0396024e8b20a765947bf1b4147355643647c366471c"
    },
    "AddRef": {
        "arm64": "fe75560bead4ac9460f5aaef89a3c60635773e12f6a3e455ae4f4aacd2c7cf52",
        "riscv64": "f2f1004cfe3dbbe0b8fb4ebe4328106bc6dbe3ec03daaa5ddddb3caa9806eed8",
        "x86_64": "70bb81a018df16ff0c3814a68e26453d3998e718d70c009905db443535c9eab5"
    },
    "AppPending": {
        "arm64": "e908df3df579ec778ca5c20c9c0a20171662c9c9d371a5339a3978b89591188e",
        "riscv64": "1ab5d7a06719d477b0855172f8427f4fdca1124bd517f8cde70f851eee635c75",
        "x86_64": "c1d748827b67074a4d24534736770ef493c436cf02c89d359176c4715041f644"
    },
    "CrxTouches": {
        "arm64": "c0dea2791ebdb9c83577db95da0d5efdbc19fce74ab3689728adf269bf04bce7",
        "riscv64": "9a2b469f5c4c3f92317b5ab95252733217285f7c0aa4687b15b95fb98be6f414",
        "x86_64": "f6692569ddbc5df0e741624078160638ba04d7ba91d47cd641273bab29a23910"
    },
    "RefStream": {
        "arm64": "c0df9d694c206ce8341665de34463158de5981fdc3fefea98f636ed241231329",
        "riscv64": "b5ad9c03e447e3627cd1f2c15c38ba4ad0fd4f92f663019e022ab5492e168ee7",
        "x86_64": "94b3c753593383e3732f16197bcc08708204f83771af26e2825a77d4f59db3ad"
    },
    "StreamRef": {
        "arm64": "92043994e23c752644216aff6a2df22731f14b982772f693aa11696b8817a248",
        "riscv64": "6db258de35c53caafc6df7c15428bf9e6e84388a68db8e3013dd666aa9159ca4",
        "x86_64": "5ab0beac4beb2f43e2981be13b051a1654c0a1ef73a69b2696c5c90a580fd312"
    },
    "DerIntGet": {
        "arm64": "23520cfb0b0c10aecc893c80687dc745cca811f573ffdbe09ef4d43efc20be4d",
        "riscv64": "e4389f459c5682a9a252f7cbfc5512f8dd673ff3c4f1af98b8d5acd0ae8322b5",
        "x86_64": "5d0eec73820690e9e830d7a1c67c3da1153af32adafb66c1fcaac4bbdf8f3ece"
    },
    "DerIntPut": {
        "arm64": "4e4a1720dcc8fcc8f2e949aa9f61cac7d59d3044f41bf9d6c90a28e4da57557d",
        "riscv64": "ff772895ba7a05616463f2f18aa997698314cba298ffbc329e790dca5566b944",
        "x86_64": "dcc7551e630c03f87c2c743a8c489975488ef263e46d63005161897059835f36"
    },
    "DerNext": {
        "arm64": "c0a36fd8ed69a547b5d76e5d349b19a9ca312805244929475408cb821ba1d58a",
        "riscv64": "fb019d49c154806aa43cbe1bb23ccb9edf69f5464fe4439f480c4e2af881b824",
        "x86_64": "dce9ac0485b909234d572854bbc662f38a97e4abe178583f31823490cc6c7d25"
    },
    "DerTake": {
        "arm64": "808fda3dbc51cfd8b7c4603a68809513942c4b9dcabd7b57a08fe034f25883f4",
        "riscv64": "698f0b97b06a43049e847b61b9aa8609b758cf3008bb87658541592a4a8c29b1",
        "x86_64": "b4c4554218ae1d563e9b184f74bb09dd6939d9b7eab546e3a4bfe80210289afa"
    },
    "DerWrap": {
        "arm64": "bc73a54732b8b45deb963bc7d206cfc8f704afc9d2025f759dbafeeeb2e3dd63",
        "riscv64": "4b7cb296d991f996472f3bde86cf0ab0a4e6950f23e9e1c92c4e91ef91722eb6",
        "x86_64": "c0567c42fa333de1df34857c9d8aa2cd5a1f0b38a8f43c98d80ff36c9294508d"
    },
    "PbKey": {
        "arm64": "98d6058ef4455a44b4f0cb039a8e4ab1f9daffa1cb2d6e484d0ffd164984e1be",
        "riscv64": "f3636d50e7bb82b2d47acc4d67a8f973b16c5b0b9bece524006256efb71e6747",
        "x86_64": "8ca815bd40f859875eee82beab641d8640c1e7455a53178e176b48bba75c57d4"
    },
    "CertSpki": {
        "arm64": "6ed3ff2f3abb987bc33497ae0cb994b7ddd7019a94edc295dd8151b5c76bd2dc",
        "riscv64": "7d8c66d01b7ff2c6d9e02edc092bd74e5bbaff32274bfd015272da2ff157bc9c",
        "x86_64": "888992b4aed14ebc08058c306fe9237ff08e606cb2f131329b04e8548f6160e6"
    },
    "CertAlg": {
        "arm64": "eb79a37d5e993aebc6747d7b34041dc4fe4625eff85e8b4e89be46a17968042c",
        "riscv64": "3d8585f80dadda46b18e4c1b4905f7bc4fa6c4c7893a755098b989ca35bfc445",
        "x86_64": "1df8390acc0f48db624c81fd36228e8e77ecc2fbe1e8314f0ec4adccda2064de"
    },
    "DerDigits": {
        "arm64": "b069f231ed1b6f489738b7590d9ff3dc978df36b929c9768b8906391728c6afc",
        "riscv64": "d674729a45e1a0f83334c0fc7d2d77421f7616b3f2acb0c076f85c5bfc06df68",
        "x86_64": "2df2d7bb4aabde62a021e845b0d30f48923489ba55b37f94b9e042b827601130"
    },
    "ExtUnderstood": {
        "arm64": "c86b27db4e29d6c901a5c0218e2b42220969da4e583c9e9060e89414cda80046",
        "riscv64": "c462a01decb9693ee2955d4c6bf34d9efe3df5279998035db84a60f0a724b1da",
        "x86_64": "8f2df33ef653c29ac8e2330f7994d9d258cdb706e18d7d64055a2a23c55d67fb"
    },
    "LowS": {
        "arm64": "e81ac773a185885a1f394eee409009649b94af5df5337c2e566ecd35a3e97f80",
        "riscv64": "6ee4a92d757ebfe2e25edfe9dff940d42aca4742a3dbd29ed0b191e4a8fdd72e",
        "x86_64": "57d60068e5fd50b2b06ebb45903cd13d7f579d30d0da8edcd7071f7313de11dd"
    },
    "ConnHandle": {
        "arm64": "af6934591933004d8e12358ee7b1a14dfa36cda7ba25fb2415dcc421c291f6ca",
        "riscv64": "48047c30a93103219526aa30bb91b116e461465676498f9e9c5ca2ee33b2747c",
        "x86_64": "f67f7797cb1c2f3c3f64222c3c91e857a77e8cba18b6392a4b7894732252a326"
    },
    "Handle": {
        "arm64": "09356d45a9d14b138f9dd85b6e7bf93f16b22cc2767445d43438cdf77dbd23d3",
        "riscv64": "ff0b5784404d96fc85d69de24103f2f87eb46a6696395de4875d2ad1fff07b5d",
        "x86_64": "09640821be38c1d973d813bf1e876ad397c737fc289684ea0d488a5a18dde501"
    },
    "ConnAt": {
        "arm64": "4f518bd96b88eaefeeecd22f5512a9b33c87e2fc732c33705d599d5425ab8f5f",
        "riscv64": "597e9a13994d0039401fbb680fd63509def8c3cb93b4ee57d3ba73bc9c819df7",
        "x86_64": "d9e0b119f3a74a4457b75119744f20e032da7946654d6b3915fb77b109f82bab"
    },
    "ConnIndex": {
        "arm64": "1a37f8890716ff1c9edaa9a501905c173e4341012dd6e247c91a48cfcb09101e",
        "riscv64": "6b05c246a0f8e0dfc2870d60f40aa1a31b2a3a9dd2700b7adf6a12d095cc044d",
        "x86_64": "067eee924d918c00e845691be0528a6fe4029fad5a427426742c95329dff429c"
    },
    "StreamAt": {
        "arm64": "06a2c98ae3fcf1bf42b224c961f29a196ec04e6018386fa0c3822388442fa5d1",
        "riscv64": "98f2e5f0458d807af712fc1185a0b8f05d58c96f7ce5b32dfd5f910dbeeb5fe3",
        "x86_64": "c64d7d3c73e5bdb9e91e52ea5b66d064509b7ba99111de406329d1c436456c19"
    },
    "StreamIndex": {
        "arm64": "b92a0b8f7706c6d7922c47274fabcbb27cbee9daa2a419b24d0574b52c327667",
        "riscv64": "17903258dd8d795fa5f937eb30e0ac6ea10f3bfdc780a3c07411c2f8e2e7fe1c",
        "x86_64": "8ff7d2f108e6ad81797c577817b7a9b01f3b820fabe354e315f0ed008ca537a0"
    },
    "RecvPN": {
        "arm64": "148171bd4b16f4b4ddec1c7c175fff195eb3f253a44b1f7ade2dccd74518a09e",
        "riscv64": "f18ff95b5da50e20143bee751c5a246d4156027d7d24a4cd905b87ef25dd788c",
        "x86_64": "41c0d725153767fee6f4381304ada3a68e8f67c07c2f1e9a59b3d1de3135bbca"
    },
    "AllocSlot": {
        "arm64": "38e224a4e23f35f4e89ec40f5a41f33dc1106a8cc7b00011e09222110952216b",
        "riscv64": "f7d1e8f2f36d34e4b99d55616c57cb4a00f4fe6cad8588177826fbc65ef004d4",
        "x86_64": "147a244aa13d9b90e69abd6deb375d374c9073a1c7560407df2123d52e26c4b2"
    },
    "RangeInsert": {
        "arm64": "48c07707e945ad9f5d49f42b11e362357ab039f4c20a34dca5092b3c5f05e5e3",
        "riscv64": "c2184cbe158d03cd6bc12000a3542f46d029fc095695ca9b8732d3c51a71580d",
        "x86_64": "4badcfb6819c841a74fc3c03deeb2b535090b549f705b9c2f0d4d0d1a47efb95"
    },
    "RangeRemove": {
        "arm64": "97bdd0a14424b26b42afe569ea485eb11b0d6e5a91685d5aaf38d935cfa35c3c",
        "riscv64": "543b04c9aac2320e47e966c0cfde930369f5a74d2f123aaf40b5b76aa919ce25",
        "x86_64": "11099a41543f8e9af11ab77325227ea1dba7a3bfa419a0f83018c8032b5c20d7"
    },
    "RangesRemove": {
        "arm64": "f89ec5759334aed13878bc861d575343647c6c0b888cf103a1fbc88dc944522b",
        "riscv64": "c4d76d07d6d3981adb38d4eacaa9925dfc872adcb6f64112a88173bdbab17b75",
        "x86_64": "1c85130518cd61e5d7dd090f88c6946fd07078ee8591fc95be072c3ad1f0ffb7"
    },
    "CryptoOut": {
        "arm64": "0df251f04a9899930049848393ecfbb077c70fe2d96961878117383f13b7e505",
        "riscv64": "4060fd4103a4a19fa049e3741c8095d5879fc7624ea1764f3f2c6ca4bef05771",
        "x86_64": "d5a24cd77b2c1044141f3143264218ea1c4aaab76d5bb2c073a975f1196e265f"
    },
    "TlsHash": {
        "arm64": {
            "linux": "3cca027f474c2d050587b2d5349bd50c802b30809026190e8d82830b5ebdb09f",
            "macos": "3cca027f474c2d050587b2d5349bd50c802b30809026190e8d82830b5ebdb09f",
            "windows": "92145db44605bb5d590e2cb3319eb0aafbacfa3eae85bea55a4968540b5b6601"
        },
        "x86_64": {
            "linux": "4931859f7bf4f50b24bf63dbd54965600e17ea111d1537f6ebd5fc3e0e9ae383",
            "macos": "4931859f7bf4f50b24bf63dbd54965600e17ea111d1537f6ebd5fc3e0e9ae383",
            "windows": "32d1bcd78b5885af75d2d39f85f3497e67796084a0e8781dddb99503ab977a73"
        },
        "riscv64": "491d101a0bfc54d7e7576a295bc3011b3ebdca966faf0f32a546827a74d25478"
    },
    "HkdfExtract": {
        "x86_64": {
            "linux": "8ff3d9d08d0020c769d97b26bd4f3cb165f0b37ead11deb01bf91e19077dbcf3",
            "macos": "8ff3d9d08d0020c769d97b26bd4f3cb165f0b37ead11deb01bf91e19077dbcf3",
            "windows": "e43b837490511a49b2c694cd74f3ba4fa858215ffbeb4af481c3205cddffbf5d"
        },
        "arm64": {
            "linux": "d46b5ac95a1a30d0ab88c98052a4d8226c7628e5453ade42f2f7906e745c2d81",
            "macos": "d46b5ac95a1a30d0ab88c98052a4d8226c7628e5453ade42f2f7906e745c2d81",
            "windows": "65e3c8a2717991efb023bee3c594aac2389f4af65716fde5764af714311dc13b"
        },
        "riscv64": "a0eebc0773524764d17578efbf90000e0110c39e91ec146290b12164a233b8c1"
    },
    "ExpandLabel": {
        "x86_64": {
            "linux": "22835e070e09b4b05c6067bf77dd9c4aae12163ff974a2f6b04c9b0f68baef2c",
            "macos": "22835e070e09b4b05c6067bf77dd9c4aae12163ff974a2f6b04c9b0f68baef2c",
            "windows": "a19a0f1957880ef28c4136ba07ce8d7045daa08a51f06a147a4ed9b063b4e9fc"
        },
        "arm64": {
            "linux": "5147647dfa631882a4090ea304aaefe6aac5614f24c14ffb1214ee6f444e19df",
            "macos": "5147647dfa631882a4090ea304aaefe6aac5614f24c14ffb1214ee6f444e19df",
            "windows": "13fcd9bb37430c1890d93cee039bf1abe4d296ba90fd37894c8987e8c0994df1"
        },
        "riscv64": "1a6f3704e1e4a17a095f6645a846a102784ace56dbbce2b091b5a961ea37175e"
    },
    "DeriveSecret": {
        "x86_64": "812d8d21a0f7e911685d1c98118e6f7252767d2fbfabc37398011d095d1413cb",
        "arm64": "5434fa40ca4c6e479b06eef31a09f5d085ac9a42115d5b0417f92589bbed2e7b",
        "riscv64": "b1dfa652efeb031a23f061725a63fb4a9438c168b343007196209cb901707cec"
    },
    "DeriveKeys": {
        "x86_64": "591461f2cf841a21d676762468b4e6aa989c42e8e3bc3ec5223419f322058fe4",
        "arm64": "e910b892ee8d93f9dc70ff5b8ba581a4e5b8b662cea24a916f266b6c2d3b4fb8",
        "riscv64": "904653dd28bd650945314d27e5862420c93ff6d93e7b7cf1f927d3a95d99f75c"
    },
    "InstallKeys": {
        "x86_64": "d529247bf3999f9ba48480fe8bcce9ac0c6ce92cbcc3db37c518ca168b67c96d",
        "arm64": "4593b025a442935a1ec83f82ad87543a633d50039e8ee54edd1f1c70f33b9890",
        "riscv64": "4f4419c779af8b5ba8a40d6a2df634aceb074da24d8307886dba9022470741f6"
    },
    "NextRxKeys": {
        "x86_64": "f91613d2d2d211b3121c2c6e1ae23e254015f9104b4141933f56ed1f88153f88",
        "arm64": "b21e28146452e16e98c76489489e831cb5227db2c06a71c193243bc183949a14",
        "riscv64": "2cdf8da09fdcd66ec35631f2f2c8c3049ef56914966ebdf1a3ebf08ec836e328"
    },
    "AppKeys": {
        "x86_64": "f595a3b68f7692f24d5688a4242848faa5c951c12fdb1e8d160852e326e3d5cc",
        "arm64": "791b6d75dc03218464c903502d841d07d232ee8564dedef7dd67c2882dca8ef3",
        "riscv64": "1aae9ac9a737166c27e4c1e976993a471ae8c847266c43c6d3070b168805c6b5"
    },
    "InitialInstall": {
        "x86_64": "f6f5e499853ba98990c81ea2ae4391e145f9e015600a1d3bb58cff1a414cc002",
        "arm64": "4dfda116016ed1bbd25ca449ddd27377efb894d26258b4590a2abbdb0f74a340",
        "riscv64": "d7a3a61fa718685cabc14566021a130650a497c1fe7909b058f58bcdf79fce2d"
    },
    "Unprotect": {
        "x86_64": "d239c58306906f0de1704b937cbc180528ba8c6aac6939fd94533ea4623c9b01",
        "arm64": "306c92dbf9d05450c0b21a31ddf1153752ea01e794562cb0bf917c137b027a3a",
        "riscv64": "db3fa64a5b16dafcb1a3f08765e18a725c75e59bfe92ce7c84393c5bfcd83dd9"
    },
    "HpCore": {
        "x86_64": {
            "linux": "6445a06df33c092249bbba0f4e8c5ca4ed6c66c2ec2a3ff2a7bdff4fca010b80",
            "macos": "6445a06df33c092249bbba0f4e8c5ca4ed6c66c2ec2a3ff2a7bdff4fca010b80",
            "windows": "08d4d88725b5996d97461e75be2e31a6fda793cbc36369cd26c0528c07dd5ab9"
        },
        "arm64": {
            "linux": "a76d5869bc05f8de0f5e7e4b517667c23c2b57474a0d1c2ff6ea5924782731c0",
            "macos": "a76d5869bc05f8de0f5e7e4b517667c23c2b57474a0d1c2ff6ea5924782731c0",
            "windows": "178be2b229af2f1d493e0b8eeae70cbbbac98fd1d8fe002e67eb02e0844aa9f0"
        },
        "riscv64": "8a1dc30086a588c41f540f79cffb08e7b952e44bfb22c57b7cc21f413b452813"
    },
    "InitialKeys": {
        "x86_64": "59d5c6ffd2c6eabd4b65d3b5e2eeb0da65cb04086bd721d9b4d0951a2a6de693",
        "arm64": "e11fb233b71aae2aa20660f933c15abdc9459f0e7a9e10a76f2c58adcbf6d776",
        "riscv64": "480ef4af834a7dd321c2b18ac5cb4a6758d28dbadf80c8c93f3de6bdf5b78c97"
    },
    "InitialDerive": {
        "x86_64": {
            "linux": "2dbe66122cf9429abc8918dd20e53bb5dd7658858f5a17ad74c78188cb512562",
            "macos": "2dbe66122cf9429abc8918dd20e53bb5dd7658858f5a17ad74c78188cb512562",
            "windows": "e5f2f409c62b520f5bc1189d74e2a4b55c9222ad00087b7a742ca063504f5018"
        },
        "arm64": {
            "linux": "cd7412bac5766f91d6c83447be4ef464cdba321012ab1a3c1de416b035778995",
            "macos": "cd7412bac5766f91d6c83447be4ef464cdba321012ab1a3c1de416b035778995",
            "windows": "aebb1f6e996fe128ea1329467eaa75466017e2eb214165f6f1038e8f7655a2c8"
        },
        "riscv64": "8ce6308e6bfe98c0e12ee4dbb8e9a9ec00874037998a9ca5907ceff600a4b2e2"
    },
    "OnFin": {
        "x86_64": "7d34d608369bab8e863fc36fce80a49b94effebe77e98b8ea4c9bd2c99c6850a",
        "arm64": "278e156cda4c2cfce6cc778605ef5ce8d7b6c326b8f8c17c457d4cd58eb32599",
        "riscv64": "72b3baac52d27bc0472d5908f884911714276999dd02c8fdb80b907c7b6ba070"
    },
    "FinMessage": {
        "x86_64": "9d42f062baaf309fb4c8603b3b446dbc2472b2b653c9ffea83994a1c940cc1f2",
        "arm64": "2847ba6b552d0016d86dde41cd191df295e3dfd403a99bb608ee6c916badd07c",
        "riscv64": "bd91cd50634284ada086fae10c4a1e4493a644e437fe33d44660599cee51efc2"
    },
    "FinishedMac": {
        "x86_64": {
            "linux": "b8dca0884856557b935be07cefa507c7daeacb3480f375b3b391b8c5f975011e",
            "macos": "b8dca0884856557b935be07cefa507c7daeacb3480f375b3b391b8c5f975011e",
            "windows": "20af866ec787f37de3956c15eb6d8ad5845f4b413a9d176f966d8972159a78b0"
        },
        "arm64": {
            "linux": "a1799ab0922797affc797121adfac2fad7620acfd19aa053c36797beccb526c2",
            "macos": "a1799ab0922797affc797121adfac2fad7620acfd19aa053c36797beccb526c2",
            "windows": "ce09f7aa89e8b3885e460f4e4ce17c22b9a8cd09c5b712838196f28765c73e5f"
        },
        "riscv64": "2e6660d4e8cfa24d3d0e2db83a8616b108c9050db7324f93e8118bd11373b186"
    },
    "MaybeKeyUpdate": {
        "x86_64": "3b22af3f589384e870965aadc975079db28c8b1ccc67b493cc07c063f191d7ed",
        "arm64": "f4327e4b4e13e05b85fe232942c4caed8e0146d24ae90d4958bd9c573ff6fe04",
        "riscv64": "c7ca7c0655bbce7b1e0a903c2b6255734349091e2d4351c4e8e37491d7e49908"
    },
    "KeyUpdate": {
        "x86_64": "8369cce742c48c77e7de69698b5d9a239d4c621c600b65d984f022ec806a961a",
        "arm64": "6c1aa052d98a88c18275836857f8ece2539ae779ee687eeae98bcf16a30ce582",
        "riscv64": "162d41b28347a671db7d648e4853c5cdefbde1d9679204e11d4298133b573458"
    },
    "HandshakeKeys": {
        "x86_64": "d4aadc2c223221bfef924579529e4416c8d41c6d71daea3e1bb21be61f49e6ae",
        "arm64": "af22df7fc9679ab741b87d65e07756295e87c623dffbc4182bb60aa7a217ae5b",
        "riscv64": "8286bb50807692399471e82feb1972aabacb518af8e02c83098f6c214dc99837"
    },
    "SendVN": {
        "arm64": "595202097972b3758a0b549245be4921e93d02a2e5e65142a011bdf0aee5bc01",
        "x86_64": "a513c8ba4d8be2fa9046b560679f6ff7af542acffa1314ae40bf386b39ed8704",
        "riscv64": "b35e8892c6877f4f81470fdcce1a82ff2e45247bdb99b8a546aaeb4a9686a365"
    },
    "PeerIDOk": {
        "x86_64": {
            "linux": "cf704fb08482706858c489808ca1efe05126b414d33494ec69daff20cda0b98e",
            "macos": "cf704fb08482706858c489808ca1efe05126b414d33494ec69daff20cda0b98e",
            "windows": "206fee5da7f052ccd3d591d04e9c56b11fb28305254b2fdbe6824b323bdb96c3"
        },
        "arm64": {
            "linux": "41999c935c875846e8182cdbce02c288e2fe6ea4f534a41ea9da65c8ad108a61",
            "macos": "41999c935c875846e8182cdbce02c288e2fe6ea4f534a41ea9da65c8ad108a61",
            "windows": "eea4ae4ab271608526340d5e230881482ba9d3404ac935bf4fc7dbf7ed54bf08"
        },
        "riscv64": "ce69544fc43dff4f79a3e6262a7d7dc76b50ffb7260b3582d4a63f5b264a0353"
    },
    "Random": {
        "x86_64": {
            "linux": "d871d14f78f1646f37207c919ab57b8e86b6a74cd0bdf11dcd87fd7592b5bc6e",
            "macos": "d871d14f78f1646f37207c919ab57b8e86b6a74cd0bdf11dcd87fd7592b5bc6e",
            "windows": "22c7f0fc84bba8984dec8755d9a78ff6eaf7a3249f79f36959098f0748770ca2"
        },
        "arm64": {
            "linux": "a5b2c42539c071ce0caf035025a30fc95d24a4b58846fc8ad6c309da349151c9",
            "macos": "a5b2c42539c071ce0caf035025a30fc95d24a4b58846fc8ad6c309da349151c9",
            "windows": "5d629b0ed77b1e85abd0212662a977786bd9cf66e79397c35dbf2f80b3f8697d"
        },
        "riscv64": "a41001f968e0d6f8161bada4dced5fd06995ee2dcbfa271ebb78c808fa8ab6b8"
    },
    "Reseed": {
        "x86_64": {
            "linux": "ba7b6756894fe6f1bb25ba33a1bcd6823bf3398fb7c86667cf5ba2785fd5fd27",
            "macos": "ba7b6756894fe6f1bb25ba33a1bcd6823bf3398fb7c86667cf5ba2785fd5fd27",
            "windows": "cdb78d6aa7a1bc3687ea775d2ae777444488815dff7742f735ca16d571799ed6"
        },
        "arm64": {
            "linux": "e8f9ef3c83bf2c6a6a8ca186deb6fd7e5e4ab3c175f7947794a87d7ea9059eb1",
            "macos": "e8f9ef3c83bf2c6a6a8ca186deb6fd7e5e4ab3c175f7947794a87d7ea9059eb1",
            "windows": "c1e6972c681f962b92936157f073842f9877349fc2dc25ae2d802eddff098ccc"
        },
        "riscv64": "8ca50ca313b2254ff6813ce1c58dd89ed4e1843a3fe892828c6695c39198f7d0"
    },
    "MessageHash": {
        "x86_64": "b2bee4e79582c734a4d88c409cf2245cdf1eee0a191a7630d1959312e2fca186",
        "arm64": "9439d3ec4fce3fe806afa810ecce436a45f4a4ab58480c0ea13f312b29c015f8",
        "riscv64": "7bc08db5627f0ff1ddf496eb462b74b3a5fbd0ea1b01df23877e5352638d3e39",
    },
    "FrameAck": {
        "x86_64": "73d132e53171376307d1e135a0c554a900d5af9a3b2958bd5605a764022d2ea9",
        "arm64": "315e860b9758d286ad2f2bc229f973e1929bc65ba68062adadf8689218619762",
        "riscv64": "0897775437e347fa7e5feb8469373d9f827d78516e09d10e26c08655ce4d74eb",
    },
    "OnAck": {
        "x86_64": "6398bb1674b112cfb1e60e0adcd2dcf36b881e21e3d8fe387f5caea18067a547",
        "arm64": "5bc5c781e06d0f1c71e5f1a948007cea4beb2d42be16f9121e07bbd2049fb651",
        "riscv64": "30280d5846d1103623b36f544d9429c7e4e064b425a0b086c26bd21fae50f02b",
    },
    "ConnTell": {
        "x86_64": "62c8c2698d3df908d4b256300accdc7f299e0999e94f16bacabbdaabd7a309ab",
        "arm64": "36c17f3d635ab5ee373f07bd5872ec1a1cff98f1f3e9fe8e46e0aa0b69e689e0",
        "riscv64": "d3f1f664ac13c59cee834a1efab0251425d115981b3201e826ae208bc3986b90",
    },
    "StreamTell": {
        "x86_64": "aefaaa47e06c379826bfd9e41a282c06a7c9305720275ed269bbe92e3c8e1f76",
        "arm64": "a093f64352d84dbb4d755767e2e7955efb92b085f41529df879858330a4eff88",
        "riscv64": "8765a057103d422806e3b78e1b1b73afa5ede971389a2769c91b48c2e2d31b8b",
    },
    "PacketBuild": {
        "x86_64": "7fdd530346c87b628e24b42065aa2c76217fb74390b138b2d0a9972f23c77e23",
        "arm64": "49d599ba6820c98b1d0c7db11ad718737576c7e22d42bcee88a570835fde77fa",
        "riscv64": "c16cc03c88c52a163df259b041abf1286ec16460a869b6ce040ec526fa9ab201",
    },
    "FramesOut": {
        "x86_64": "4f2fadeaa0e8e1efc7c0096bada9861025bc2637d9f587bdcce0dbfe58107814",
        "arm64": "bd1bb1a20f58f35518565d2f727a9eb5fa07b5ed203f558b1b42956e2271615e",
        "riscv64": "099309c8d7bc09fda5a95d23fba43f234510453bb8bdc886802737ca97f2e7da",
    },
    "AppFrames": {
        "x86_64": "3ba97ed646a19214f85696488b84eef09ad009b2c76d459af2d1f45f3e1d0543",
        "arm64": "9ae7946486a58cc1e9c557213c64c27c38316fa9b05e950ae94d8c00b1ae799e",
        "riscv64": "ccc561b3908f6aa0a379f59b8e22530786aa283dcaa54c8f0d5e56e48b4a527b",
    },
    "StreamOut": {
        "x86_64": "364cc06adb820746b5db3e606f455e52b958c8d3799abad2dbcf0817e00c1c6c",
        "arm64": "c173d2f895ab6f5525fcbf6c3ae56fcffd86e039b8800633b5c09300844dbee6",
        "riscv64": "3e65ce44a369688d870449b40d8f3a123df348830ced21c152eea3e1722fb877",
    },
    "StreamFrame": {
        "arm64": "2b48f3766446b6691ba3f7c12dfe8bd862a21f3497a15545c4fa1a5512beae0b",
        "riscv64": "7d7af4d840e92c48fb90a85971e2637e3b5d49e70a6171b66e7fe70be1c65449",
        "x86_64": "983a323a218b0486057bdbb2ad7f34515f03942990b204f88bbe5039756cf36f"
    },
    "OnClientHello": {
        "arm64": "03cfeb6766f6a82d752891c3b5e8b720ee7b32db05eb4d2984df8afd4ef61320",
        "riscv64": "fec15b5eb71fbc932d7a6f65bbb3c308c97b8b0f3811ac9697580e791d6c6c0d",
        "x86_64": "59fec94ac32a342d5fd6ce17eead4cddc851b434c415a4e7178280e4fe3b942d"
    },
    "OnEE": {
        "arm64": "364108a9825c7f2047f2263783ceecc3145b119c066681c510bfb3ad1c3b2dd2",
        "riscv64": "9e4c0b2a1f100502a7334d2a656a48720d9f170a536f5bef988729d01e8ff55d",
        "x86_64": "f56fc8847686c687892f648a4723025f3a47fcf1d78786cfb06f9cdacfaab4cb"
    },
    "TPRead": {
        "arm64": "f9f4de1661e570406e6a6a277cb34633cd65996bb3d09db92d113a243566dde8",
        "riscv64": "4ae1b142a4e2d2797e6f17d1b97bc39e1e5d61b31908b793a78df6ca54e44006",
        "x86_64": "15dad0c971ec8b2875f9bdca4a77338c241f9edcea8497623c8356d673bf83b0"
    },
    "TPWrite": {
        "arm64": "0e55d86ca6e1ffe69df733210e961370e20baf7e5b6f1170a4d9c5ea927b8de3",
        "riscv64": "ea31eb180a7fef75d24a59ca57903bc43e7ba311baa76c2635681346a5d90c51",
        "x86_64": "c33efd3d9fd508834b55aea8e1fb565ee78e12ddadfc190545131cbc7cee66cb"
    },
    "AckFrame": {
        "arm64": "46f14dfc3ddb0421166937887273877f463ee1bbc42019cc7c94ec9a8b583c76",
        "riscv64": "fd7e88ab27e012f45f4d63d794bfeffc5ed5d5c88a2664af5522bafb12dc3655",
        "x86_64": "4c3cd262da78c566b1c9413c22443683f678d6e51e078a814dd3de9f00bc431f"
    },
    "OnLossTimer": {
        "arm64": "7ab479c583026bc4a61168b0158504a76d9f6cd2af71729007a337caebd5b6e2",
        "riscv64": "e86e1360b71afc950cb8637ff650c01f626e47acf55b2eb27dca46175208c662",
        "x86_64": "23192880d60e29528ceb5be296dc5e12bec4f801d0a2d5fb25eaf30fd801e60f"
    },
    "FrameNewCid": {
        "arm64": "0e75e947ed1329aaf4d548afd085070a665a926cc75131a82abde89c40ddf050",
        "riscv64": "2b50c995f5c0f8dbd39fc002191e47af7638e9e9788c0ee971313e54b210743e",
        "x86_64": "4a33aa9bfa1502d5a6638118bf681bd8e0226622b52927240fa10736e2bb080c"
    },
    "OnCR": {
        "arm64": "3eba2da1eff313ab1d51f508cf46384fa0e74cb69cb5f3aa9c31b12e7275a2cf",
        "riscv64": "3c119ffced6272bcec5460fbd933b5d532815064185cc1729157e436f89351a6",
        "x86_64": "f152557a7cd38c080938fc3e8b97ad471bf63013cd3ce211add35d9544b9026b"
    },
    "SigalgsOk": {
        "arm64": "ba673f87ee98e8856b5f6da56a2edb8110294c3f9087db5bc031aa58b57af8eb",
        "riscv64": "321aafc603c67398b87a15dcbfb9688fed65519ead16335857fb0053a4cbb5f2",
        "x86_64": "d4158adebced2ff2b6ccea5962efde9b1ab0a028a829bd934b2ae673b05961d4"
    },
    "PhaseStart": {
        "arm64": "901011af6e213c11b76853a63f60529423222a3a26b567c4f56fa8b78d6e86f5",
        "x86_64": "ff1a65c903f02bed89282b0751f2ac2a976c48d07e1253c4aafc11e7cee0a24a",
        "riscv64": "6bd8068f83fba025fdcaa7c5772210b9f544acf0223fa3b96faf7665ced8ba52",
    },
    "ConnClose": {
        "x86_64": "2faead3fd9b03c3d7516430b4ed793150c1c437cd7b2780ccee5e698d766da5e",
        "arm64": "ddd8e3bf6068a935f39580db8358fc758d2ae5ed7a7ced97db4439317559d2af",
        "riscv64": "92d4f25af616b029f1d66976d25e52cf49ecab31d623398c539358e5d159be53",
    },
    "ConnDrain": {
        "x86_64": {
            "linux": "f0b17a76fbefc99e8e7a25591b1fa90d2ee1c8763c87e5870f385e5cca631ccf",
            "macos": "84b511e6f4cffae4bfdd2287d9dfbbefcf1406e00e59cdb00c2b6767e4fefa46",
            "windows": "84b511e6f4cffae4bfdd2287d9dfbbefcf1406e00e59cdb00c2b6767e4fefa46",
        },
        "arm64": "a9e0992a9c5dde44736159524d071a3114138b0c00269dc2320d41c91363cc0c",
        "riscv64": "86fe2bca638034a7f4d9564d46e743f0b967e1750825bd48107acf94a30cf5d3",
    },
    "CloseTimer": {
        "x86_64": "88a754a02ef41fb6a9fccf9ae1e413cec6f1f9288a9b7841cef4fa75fdbdd62e",
        "arm64": "9a38fef55b0fa38ba2a0a58b830a7c2cb7e8641d28596629d68bad2b67edb505",
        "riscv64": "5c83a20183043167e4713865a3258b6246553391cc56a8795f785978907ee1a4",
    },
    "IdleReset": {
        "x86_64": "c0429e9eff3142b33a3dae5ccf2bea0fdcb3f5a96f98ff2213a6ac4e33ae29b9",
        "arm64": "b644c5d249e486a243bf2ca09f9bf537e545a1d0ba7aeb515104b63fbdc7424d",
        "riscv64": "1a64e2398b94f814d53174d5f64178e0d1a6372681baaeed176491984a0192dd",
    },
    "AlpnLibp2p": alpn.IMAGES,
    "CidIs": {
        "arm64": "96684ed4e4a0acc31385bce6b23049e39b7243f6abe6900f582f7035ac3e48dd",
        "x86_64": "9612d0f8a5612a3cc38775fe81dc3712b28f94474a3b1eefc73ec0e0a7d4d447",
        "riscv64": "c68242c8ecf94826f359bade8bf90365ebd11ffab7b9b154d639e0dcc49d4c31",
    },
    "BytesIs": {
        "arm64": "2cc965587ed82b5ec38e80716b70a843d94ac2e34366760691ee5a5a887276f6",
        "x86_64": "aae37861fd9d4e3fefb2ab2ee5f686e5ae37e2d35d3da340f769295df6a64458",
        "riscv64": "60972ab82f8a8a1c7a364990af5a8ba4979677651b80066f6ee3a12b68825eb0",
    },
    "Equal": {
        "arm64": "b88f424681fe7f44b755f61dd3588f938df9bb5ac7e88ff8cf2d2c76d35ea19f",
        "x86_64": "d8891bf6b1e6ea72a1fafca41c8cff700e43779b8707be5541efa61aef5e9857",
        "riscv64": "647a64c5e9bae005839b394ab23d59972c5e1f5d379777686bfa2be30523791b",
    },
    "CCAckedRFC": {
        "arm64": "b13d0d66a1f8f5f8d3dd2dec4632e4f144004f2a3fd90930c159391c4002fbcf",
        "x86_64": "167327b260d97540c19d5f219150d868cdadd137de663f3f4cc2b8ca8bee31ae",
        "riscv64": "8d674e1fb555bc9c718efb7d4c6f246c151ca42368fe0967b3136d09e1a60a9e"
    },
    "Copy": copy.IMAGE_DIGEST,
    "Zero": zero.IMAGE_DIGEST,
    "RecordAt": {
        "arm64": "d204aa340d3aac47b64045b04ecfb2e57370c5bd4d565825eb5ae19119965882",
        "x86_64": "9367e228b26230e0ec4c99f134ac31630815bcdde2be2d6eeb347cb8e049890a",
        "riscv64": "7d0d629c8d34f50ab613593af130a192878f56b8a5d800c96ac6e25f87265019"
    },
    "Nonce": {
        "arm64": "5dde7f8b4361e24db004ceacbec1def5e383f2779fabaef560c3c388ba5b3bd2",
        "x86_64": "7793b5ea7dfb2e462a9c814f0b246087aabf4c15e63ccb60683e0e790ade5d02",
        "riscv64": "2f311697905b039888fa8f737b504adba13fc2d7b507177e4e11649269f01beb"
    },
    "PNDecode": {
        "arm64": "6356f18ad1fe182bb7cb4817ee70ddda9a3b876ea8f62e71c4aec6b4026cdbf9",
        "x86_64": "a07968ddd9852e47e88a93a024522c7c9f42a43aa915786cb6ff492e840d97bf",
        "riscv64": "95357a1ebba1c73353e1d08cbf58e28fd1d8c6622d9c069b6b14a944811a8e10"
    },
    "MaskHeader": {
        "arm64": "094d7a7afe6c6bd3e7d11e24ae35e36d8662a110968fd0e6797c932c7a4f1b67",
        "x86_64": "1346eae901dfb5d5d86da7760f313ff30f9c9fa8c6eb68e428297d6244650f05",
        "riscv64": "b737a644aa0d07900dd7e493dfb8b7cb6e0a31b99a99b0c17fb7334aa1e21b0c"
    },
    "Vget": {
        "arm64": "74bf87cd4180ba65869f42538451661eea83a93fa5e02ad3b3220d9ab439fce8",
        "x86_64": "73c5113b5e13d5832e91bcd25c5b7c4aa352d0e231b42d17e539c7d8fc5faebb",
        "riscv64": "23e639e512b337141731c7eefcee836e4241b7add679a4339d82a7feedee647d"
    },
    "Vput": {
        "arm64": "d18f8a422fa54dfc178d03bef5b5dfbb707b5f4379a4b1f4c5a816557469bcc5",
        "x86_64": "12fd56695e7fe540305d93975e62b655c491972825016adf2815d917ebfbb09b",
        "riscv64": "f19bef28c74c0dcd61f42395535a4c834830a287b863aff5edf8af7f18e38e35"
    },
    "PTOPeriodUncapped": {
        "arm64": "3951c80aa6510cd7e01f2c360d3d01fc6956726d7ebe4a3858365dc09ff48a98",
        "x86_64": "c25c10c967346ce1dd472dde4449b08cca2821d90b8483b90ee2cc93bd149384",
        "riscv64": "4630f698043106b36f27959225d8be81c816f7c799b79e694285d494e53ecd39"
    },
    "CCLost": {
        "arm64": "cec947a3d7060a975a0844278149f4cbb489cb9e0e43fb9659ba9407c43a532a",
        "x86_64": "3e8681add333ee83a488cbb38107539b8e218da2f7b084a8f14223459b27d263",
        "riscv64": "e357ee61b7321f302e2a996f19b269e142627d4d21eee1730180a152bd323d1a"
    },
    "RTTSample": {
        "arm64": "6ca1204cf5f3ae6098fd9268af53547bd724112b0fee21e3e4d1b041385cd388",
        "x86_64": "af68ae75a92d40bb363207101a48d5c05b115d30e3178c527592541120ced44b",
        "riscv64": "729dc77f1c292242559e8dd49e86873bd00f751c6a1b41fb48829c3eacd6ec12"
    },
    "Elicit": {
        "arm64": "7b58eac0955cf60c7ba6e85f06c673866fbc1bfb36a5a69984895b898e604f2f",
        "riscv64": "7bd2b56ac60b2e17ec4f8736d88202455df0a844ef1d6cbd95b6f863a626f9b9",
        "x86_64": "702f47b76cbaf10e262c67f4f2d925f8526489c34b8d7cefca45413c7f3ee49e",
    },
    "StreamResetAcked": {
        "arm64": "6763a639702dd06f4f900a5a12a61088333562b548a9c9d8445b3be47353867b",
        "riscv64": "2ed1f47e4f3933b66e02ce46d7bea92d07bf8ca3c46fa883652078a36eb51660",
        "x86_64": "1eb9efde72f44ec771e69a7b3cd3f580cd843a745137dbe5467db41f5d4a1ee7",
    },
    "Put16": {
        "arm64": "61e7b0b25f15afd6d73a2e97a379c8e13aa09d3fcd777430eb62a1d12a7ebed4",
        "riscv64": "b61cb8cf53b73bba5199827e073e422378f8fa5b1f77b0308c354ac1f288653a",
        "x86_64": "3700439e0c80395cd1d57c2048913b3517581b669adb7c9390d3516d2d47238a",
    },
    "Put24": {
        "arm64": "33f3be93b6d83f3f7fee9f89be03cbbb29ef03bf88aed1b405c3e6f8863970c8",
        "riscv64": "70e383477dc665e99c7971b4087ddc42689d5f0febb23618f931b2646c5c2572",
        "x86_64": "0ced6de932f1c25da0b188d5a690d7f1cb810a9680d56ea00bd7db4abe4df4cb",
    },
    "Get24": {
        "arm64": "b492da7141756e40a84a6703e856d7fad731d8ad47191e4824904eeafa93bea7",
        "riscv64": "f66c471a33b257e11fdbb5ef4464789f2df7dc4d6d3237d9c81933295f1b12c5",
        "x86_64": "55150e8b547290305fddaf1598cf95cae01d6ba8c5fdde0d382a29f7e2774859"
    },
    "Rd8": {
        "arm64": "3faf56453992ca82dcd96c90c9ca998f075080d9cb4de350bf7aa1f58b1125a2",
        "riscv64": "9fd1613dc205a73fc52349031105aecb6c3d641408299e75800e9dbb313b74fd",
        "x86_64": "0d4f40f18730ef8d3490a6a9c20e78a16372f39d2ac40cc14bc92d5edea0d999"
    },
    "Rd16": {
        "arm64": "d2d400ecce206962445eb103b5aaeedfda57dc26abb80a47be7f1afab092e27d",
        "riscv64": "16fe6e7f0fd2e0cbd6f9fe2ae118a7e32e93df6231fad2375d81de63dc2edac1",
        "x86_64": "2a5ea0c8c0f2bc8c4f7b201799f13e1fa39f47384ed8a4905a533fea078a59cc"
    },
    "Rd24": {
        "arm64": "7817d37e12abdab88344eae257d43e8592f6f35ebc76bfe424669cd6d96a20cc",
        "riscv64": "77a7c6fa8dc94b6daba068ec847ce7cf38313429a8ccc5e34c6c061f163a0c39",
        "x86_64": "50b42837b2199215d81dcc6ef34fe93fbd92ed07351ccd94f1874304270cce03"
    },
    "Vlen": {
        "arm64": "2a91f02f9f749499465b6199feff1a5d51400386a4d88b2ac32bb1dd0f61087d",
        "riscv64": "d6502ee0914348f7ed16e4b34f2f7c800057742e35d448ab03f7796c7690615a",
        "x86_64": "5e34c3d38e2e56ad8420e1f9f0e3979615d63c7c4506ad8b30d5fa708fec9dec"
    },
    "Vput2": {
        "arm64": "1a487289810debebd308e133d0699a4eaec097a9e13548f8bd859cb3a137765f",
        "riscv64": "d46628110ebe4a14991dc5c69cc0c0c72f8f6553816a71520736c869aac558bd",
        "x86_64": "151663fd13b9dd343df779d25417a263c7d2efb29de9f09597b516e0a96e5142"
    },
    "Space": {isa: spec[0] for isa, spec in space.IMAGES.items()},
    "MayElicit": {
        "arm64": "159409b1e7cd421c85e0d62b32b407c5d63600540414a88202b31743dc5ddb65",
        "riscv64": "1c41c68ff539b6ac8f11f22e2104763bb3cc024ad0c33f9055986461620fa4dc",
        "x86_64": "a1b2beb6e23499d8e620a48a9cefc9327aa79cb86f956e74b10d5ae9040a08d8",
    },
    "RingFree": {
        "arm64": "6e5c3527ad5c302a05fb18205ecd873769f00329cc8bd4a02195b85d0ca097ee",
        "riscv64": "34333c397464887f78bf3cda74062c8bc5388c1a8864531a34a288ca3749be93",
        "x86_64": "6fb1e16b0d8c20978d17fbfa17d88e132434168117f1592f0ded1ca0aa07bea9"
    },
}

# Driver, requirements document, and separately executable reference vectors.
LEAVES = {
    # Nested callers consume already checked records, including the separate
    # Vlen and Space drivers below. Keep the registered order within each group.
    **{k: v for k, v in REGISTERED.items() if v[0] is not nested},
    "Elicit": (elicit, "packets", True),
    "StreamResetAcked": (reset_acked, "streams", True),
    "Put16": (put16, "node", True),
    "Put24": (put24, "node", True),
    "Get24": (get24, "node", False),
    "Rd8": (rd8, "tls", False),
    "Rd16": (rd16, "tls", False),
    "Rd24": (rd24, "tls", False),
    "Vlen": (vlen, "node", False),
    "Vput2": (vput2, "node", False),
    "RingFree": (ring_free, "recovery", True),
    "MayElicit": (admission, "packets", False),
    "Space": (space, "connections", False),
    **{k: v for k, v in REGISTERED.items() if v[0] is nested},
}


NATIVE_SYSTEM = {name: "windows" for name in winsock.WINDOWS_ONLY} | {"ShellFcntl": "macos"}


def systems_for(name, isa):
    if name in NATIVE_SYSTEM:
        return (NATIVE_SYSTEM[name],) if isa in ("arm64", "x86_64") else ()
    return ("linux",) if isa == "riscv64" else ("linux", "windows", "macos")


def boundary(name):
    if name in NATIVE_SYSTEM:
        return "shell"
    return "shell" if name in ("ShellBind", "ShellReceive", "ShellSend", "ShellWait", "ShellClock", "ShellClose", "ShellInit", "ShellAddress", "ShellSockaddr") else "core"


def artifact_name(name, system):
    binary = "loop" if boundary(name) == "shell" else "runner"
    return binary + (".exe" if system == "windows" else "")


def image_digest(name, isa, system):
    pin = IMAGES[name][isa]
    return pin[system] if isinstance(pin, dict) else pin


def module_name(name, suffix):
    if name in ("TlsHash", "MessageHash", "Reseed", "Random", "PeerIDOk", "SendVN", "HkdfExtract", "ExpandLabel", "DeriveSecret", "DeriveKeys", "InstallKeys", "NextRxKeys", "AppKeys", "HandshakeKeys", "KeyUpdate", "MaybeKeyUpdate", "FinishedMac", "FinMessage", "OnFin", "InitialDerive", "InitialKeys", "InitialInstall", "HpCore", "Unprotect"):
        return f"Quic{name}{suffix}Registered"
    if name in ("FrameAck", "OnAck", "ConnTell", "StreamTell", "PacketBuild", "FramesOut", "AppFrames", "StreamOut", "StreamFrame", "OnClientHello", "OnEE", "TPRead", "TPWrite", "AckFrame", "OnLossTimer"):
        return "Quic" + name + suffix.replace("X86_64", "X86") + "Equal"
    if name in ("CryptoOut", "OnCR", "FrameNewCid", "FrameStream", "OnStreamFrame", "SegmentAdd", "CertExts", "DerTime", "OnResetStream", "OnStopSending", "OnMaxStreamData", "PeerStream", "FrameClose", "RecordSent", "OnStreamWrite", "OnOpenStream", "StreamNew", "ConnFree"):
        return "Quic" + name + suffix.replace("X86_64", "X86") + "Complete"
    if name == "ShellBind" and suffix == "RISCV64":
        return expected_module_name(name, suffix) + "Linux"
    if name in ("ShellBind", "ShellReceive", "ShellSend", "ShellWait", "ShellClock", "ShellClose", "ShellNow", "ShellFcntl"):
        return expected_module_name(name, suffix) + "Equal"
    if name in winsock.SERVICES:
        return expected_module_name(name, suffix) + winsock.SERVICES[name][0].title()
    if name in ("Conn", "Stream"):
        return f"QuicLookup{suffix}Equal"
    if name in ("ConnDeadline", "OnClose", "OnStreamReset", "V3", "CheckEvent"):
        return f"Quic{name}{suffix}Equal"
    if name == "OnStreamClose":
        return f"QuicStreamClose{suffix}Equal"
    if name in ("DropSpaceRecords", "HistoryReserve"):
        return f"Quic{name}" + suffix.replace("X86_64", "X86") + "Equal"
    if name == "TPInt":
        return f"Quic{name}{suffix}Baseline"
    if name == "SetLossTimer":
        return f"QuicSetLossTimerRFC{suffix}Baseline"
    if name == "StateSize":
        return expected_module_name(name, suffix) + "Equal"
    if name in ("V2", "Action", "PersistentCongestion", "ShellInit", "ShellAddress", "ShellSockaddr"):
        return f"Quic{name}{suffix}Equal"
    if name in ("WakeAt", "HeapRoom"):
        return f"Quic{name}" + {"ARM64": "ARM64", "X86_64": "X86", "RISCV64": "RV"}[suffix]
    if name == "Slot":
        return "QuicSlot" + {"ARM64": "ARM64", "X86_64": "X86", "RISCV64": "RV"}[suffix] + "Baseline"
    if name == "Layout":
        return expected_module_name(name, suffix) + "Replay"
    if name == "RangesAdd":
        return "QuicRangesAdd" + {"ARM64": "ARM64Public", "X86_64": "X86Equal", "RISCV64": "RISCV64Equal"}[suffix]
    if name == "RingTidy":
        return "QuicRingTidy" + {"X86_64": "X86", "ARM64": "ARM64", "RISCV64": "RV"}[suffix] + "Registered"
    if name == "StreamHandle":
        return "QuicStreamHandle" + {"X86_64": "X86", "ARM64": "ARM64", "RISCV64": "RV"}[suffix] + "Call"
    if name in ("DerSigPut", "DerSigGet"):
        return f"Quic{name}{suffix}"
    if name == "StreamRead":
        return "QuicStreamRead" + {"X86_64": "X86", "ARM64": "ARM64", "RISCV64": "RV"}[suffix] + "Equal"
    if name in ("CvPut", "CertMessage", "AppendIn"):
        return f"Quic{name}{suffix}"
    if name == "HeapAlloc" and suffix == "ARM64":
        return "QuicHeapAllocARM64Baseline"
    if name in ("HeapFree", "HeapAlloc", "StreamFree", "StreamDropRx", "Confirm", "HandshakeComplete", "DiscardSpace", "DetectLoss", "RecordGone", "RefLost", "RefAcked", "StreamAcked", "StreamAdvance", "StreamDrop", "StreamResetLocal"):
        return f"Quic{name}" + suffix.replace("X86_64", "X86")
    if name == "TlsAppend":
        return f"QuicTlsAppend{suffix}Aligned"
    if name == "OnVN":
        return "QuicOnVN" + suffix.replace("X86_64", "X86") + "Aligned"
    if name == "CidPut":
        return f"QuicCidPut{suffix}Linked"
    if name in ("Room", "CheckAddr", "RxLimits"):
        return f"Quic{name}{suffix}"
    if name in ("CryptoUnacked", "StreamFind", "CrxCompact"):
        return "Quic" + name + suffix.replace("X86_64", "X86") + "Equal"
    if name in ("AssignIDs", "StreamCredit", "StreamLost"):
        return f"Quic{name}{suffix}Equal"
    if name in ("AddRef", "StreamRef", "AppPending"):
        return f"Quic{name}{suffix}Equal"
    if name == "CrxTouches":
        return "QuicCrxTouches" + suffix.replace("X86_64", "X86") + "Equal"
    if name in certificates.ALIGNED:
        return f"Quic{name}{suffix}Aligned"
    if name == "DerWrap":
        return f"Quic{name}{suffix}"
    if name in certificates.CALLS or name in certificates.WINDOWS:
        return f"Quic{name}{suffix}"
    if name in slots.CHECKS or name in ("ConnHandle", "Handle", "RefStream", "ConnFind", "ConnFindODCID"):
        return "Quic" + name + {"X86_64": "X86", "ARM64": "ARM64", "RISCV64": "RV"}[suffix]
    if suffix == "X86_64" and name in ("RangeRemove", "RangeInsert", "RangesRemove", "AllocSlot"):
        suffix = "X86"
    stem = f"Quic{name}{suffix}"
    return stem if name == "Space" else stem + "Baseline"


def expected_module(name, suffix):
    if name in ("CheckAddr", "Room"):
        return f"Requirements.Quic{name}{suffix}Equal"
    return "Expected." + expected_module_name(name, suffix)


def expected_module_name(name, suffix):
    if name in ("TlsHash", "MessageHash", "Reseed", "Random", "PeerIDOk", "SendVN", "HkdfExtract", "ExpandLabel", "DeriveSecret", "DeriveKeys", "InstallKeys", "NextRxKeys", "AppKeys", "HandshakeKeys", "KeyUpdate", "MaybeKeyUpdate", "FinishedMac", "FinMessage", "OnFin", "InitialDerive", "InitialKeys", "InitialInstall", "HpCore", "Unprotect"):
        return f"Quic{name}{suffix}Registered"
    if name == "OnStreamWrite":
        return "QuicOnStreamWrite" + suffix.replace("X86_64", "X86") + "Machine"
    if name == "RecordSent":
        return "QuicRecordSent" + suffix.replace("X86_64", "X86") + "Machine"
    if name == "FrameClose":
        return "QuicFrameClose" + suffix.replace("X86_64", "X86") + "Machine"
    if name in ("FrameAck", "OnAck", "ConnTell", "StreamTell", "PacketBuild", "FramesOut", "AppFrames", "StreamOut", "StreamFrame", "OnClientHello", "OnEE", "TPRead", "TPWrite", "AckFrame", "OnLossTimer", "CryptoOut", "OnCR", "FrameNewCid", "FrameStream", "OnStreamFrame", "SegmentAdd", "CertExts", "DerTime"):
        return "Quic" + name + suffix.replace("X86_64", "X86") + "Machine"
    if name == "OnResetStream":
        return "QuicOnResetStream" + suffix.replace("X86_64", "X86") + "Machine"
    if name == "OnStopSending":
        return "QuicOnStopSending" + suffix.replace("X86_64", "X86") + "Machine"
    if name == "OnMaxStreamData":
        return "QuicOnMaxStreamData" + suffix.replace("X86_64", "X86") + "Machine"
    if name == "PeerStream":
        return "QuicPeerStream" + suffix.replace("X86_64", "X86") + "Machine"
    if name == "OnOpenStream":
        return "QuicOnOpenStream" + suffix.replace("X86_64", "X86") + "Platform"
    if name in ("StreamNew", "StreamFree", "ConnFree"):
        return module_name(name, suffix)
    if name in ("ShellBind", "ShellReceive", "ShellSend", "ShellWait", "ShellClock", "ShellClose"):
        return "Quic" + name + suffix.replace("X86_64", "X86")
    if name in ("ShellNow", "ShellFcntl"):
        return "Quic" + name + {"ARM64": "ARM64", "X86_64": "X86"}[suffix]
    if name in winsock.SERVICES:
        return "QuicWinsock" + {"ARM64": "ARM64", "X86_64": "X86"}[suffix]
    if name in ("Confirm", "HandshakeComplete", "DiscardSpace", "DetectLoss", "RecordGone", "RefLost", "RefAcked", "StreamAcked"):
        return module_name(name, suffix)
    if name in ("StreamAdvance", "StreamDrop", "StreamResetLocal"):
        return module_name(name, suffix) + "Complete"
    if name in ("Conn", "Stream"):
        return f"QuicLookup{suffix}Targets"
    if name in ("ConnDeadline", "OnClose", "OnStreamReset", "V3", "CheckEvent"):
        return f"Quic{name}{suffix}Targets"
    if name == "OnStreamClose":
        return f"QuicStreamClose{suffix}Targets"
    if name in ("HistoryReserve", "StreamLost"):
        return f"Quic{name}{suffix}"
    if name == "DropSpaceRecords":
        return f"Quic{name}" + suffix.replace("X86_64", "X86") + "Baseline"
    if name in ("WakeAt", "HeapRoom"):
        return f"Quic{name}" + {"ARM64": "ARM64", "X86_64": "X86", "RISCV64": "RV"}[suffix]
    if name == "Slot":
        return "QuicSlot" + {"ARM64": "ARM64", "X86_64": "X86", "RISCV64": "RV"}[suffix] + "Baseline"
    if name in ("Layout", "StateSize"):
        return f"Quic{name}" + {"ARM64": "ARM64", "X86_64": "X86", "RISCV64": "RV"}[suffix]
    if name in ("Action", "StreamRead", "CrxCompact", "RangesAdd"):
        return f"Quic{name}{suffix}"
    if name in ("V2", "ShellInit", "ShellAddress", "ShellSockaddr", "PersistentCongestion", "DerSigPut", "DerSigGet", "RxLimits", "StreamCredit", "AssignIDs", "CryptoUnacked"):
        return f"Quic{name}{suffix}Baseline"
    if name == "StreamFind":
        return "QuicStreamFind" + suffix.replace("X86_64", "X86")
    if name in ("AddRef", "StreamRef"):
        return f"Quic{name}{suffix}"
    if name == "AppPending":
        return f"Quic{name}{suffix}Baseline"
    if name in certificates.ALIGNED:
        return f"Quic{name}{suffix}Aligned"
    if name == "DerWrap":
        return f"Quic{name}{suffix}"
    if name in certificates.CALLS or name in certificates.WINDOWS:
        return f"Quic{name}{suffix}Baseline"
    provider = module_name(name, suffix)
    return provider.removesuffix("Baseline") if name in ("AllocSlot", "RecvPN", "HeapAlloc") else provider


def symbol(name):
    special = {"HkdfExtract": "quic_hkdf_extract", "ExpandLabel": "quic_expand_label", "DeriveSecret": "quic_derive_secret", "DeriveKeys": "quic_derive_keys", "InstallKeys": "quic_install_keys", "NextRxKeys": "quic_next_rx_keys", "AppKeys": "quic_app_keys", "HandshakeKeys": "quic_handshake_keys", "KeyUpdate": "quic_key_update", "MaybeKeyUpdate": "quic_maybe_key_update", "FinishedMac": "quic_finished_mac", "FinMessage": "quic_fin_message", "OnFin": "quic_on_fin", "InitialDerive": "quic_initial_derive", "InitialKeys": "quic_initial_keys", "HpCore": "quic_hp_mask", "Unprotect": "quic_unprotect", "InitialInstall": "quic_initial_install", "SendVN": "quic_send_vn", "PeerIDOk": "quic_peer_id_ok", "OnClientHello": "quic_on_client_hello", "OnEE": "quic_on_ee", "TPRead": "quic_tp_read", "TPWrite": "quic_tp_write", "OnCR": "quic_on_cr", "TPInt": "quic_tp_int", "ConnFindODCID": "quic_conn_find_odcid", "OnVN": "quic_on_vn", "AssignIDs": "quic_assign_ids", "RecvPN": "quic_recv_pn",
               "PTOPeriodUncapped": "quic_pto_period", "CCAckedRFC": "quic_cc_acked",
               "CCLost": "quic_cc_lost", "PNDecode": "quic_pn_decode", "RTTSample": "quic_rtt_sample"}
    if name in special:
        return special[name]
    return "quic_" + re.sub(r"(?<!^)[A-Z]", r"_\g<0>", name).lower()


# quic_cert_message now writes its lengths directly. The historical replay
# retains its earlier seven-call roster.
PUT24_CALLERS = {"quic_cv_message": 1, "quic_client_hello": 1,
                 "quic_server_hello": 1, "quic_server_flight": 1}


def requirements(root, function, section):
    text = (root / f"docs/reference/{section}.md").read_text()
    label = "## Function " + chr(96) + function + chr(96) + "\n"
    require(text.count(label) == 1, f"missing/duplicate requirements for {function}")
    entry = text.split(label)[1].split("\n## ")[0]
    claim = entry.split("\n### Results\n")[0].rstrip()
    for heading in ("Caller must", "Function does", "Function never"):
        require(claim.count("\n### " + heading + "\n") == 1, f"unregistered {heading} for {function}")
    require("`equal`" in claim and "](" in claim, f"missing equal claim or statement link for {function}")
    return claim


def bind(args, manifest, name, driver, prefix, model, placements=None):
    # All readers check loaded bytes, mappings, relocations and incoming branches.
    function = symbol(name)
    sha = digest(model)
    records = []
    for target, artifact in manifest["artifacts"].items():
        system, isa = target.split("-")
        path = args.artifact_root / artifact["path"]
        require(path.stat().st_size == artifact["size"] and digest(path) == artifact["sha256"],
                f"changed artifact {target}")
        inputs = args.objdump, path, target, model.read_bytes(), sha
        if placements is not None:
            placement = placements[target]
        elif driver is space:
            placement = space.check(args.objdump, path, target, model, callers=space.CURRENT_CALLERS)
            placement.update(format=admission.FORMATS[system], image_sha256=sha)
        elif driver is nonce:
            sites = ast.literal_eval((model.parent / f"{name}-{target}.txt").read_text())
            placement = driver.check(*inputs, sites)
        elif driver in (elicit, reset_acked):
            incoming = ast.literal_eval((model.parent / f"{name}-{target}.txt").read_text())
            placement = driver.check(*inputs, incoming)
        elif driver is get24:
            placement = put24.check(*inputs, callers={"quic_tls_feed": 1}, symbol_name=function)
        elif driver is put24:
            placement = put24.check(*inputs, callers=PUT24_CALLERS)
        else:
            placement = driver.check(*inputs)
        target_sha = image_digest(name, isa, system)
        require(placement["image_sha256"] == target_sha, f"wrong reviewed image for {function} on {target}")
        expected, theorem = statements(name, prefix, system)
        records.append(dict(function=function, proof="equal", isa=isa, os=system,
                            boundary=placement["format"] + "/" + boundary(name), source_commit=args.source,
                            artifact_sha256=artifact["sha256"], linked_entry=placement["entry"],
                            call_count=len(placement["calls"]), image_sha256=target_sha, placement=placement,
                            expected=expected, theorem=theorem))
    if args.isa == "x86_64" and placements is None:
        artifact = manifest["artifacts"]["linux-x86_64"]
        stem = function.removeprefix("quic_")
        if driver is reset_acked:
            stem = stem.replace("_", "-")
        mapping = HERE / (stem + "-x86_64-llvm23.json")
        command = [sys.executable, "-I", HERE / "check_x86_llvm_binding.py", "--linked"]
        for label, path, pin in (
            ("object", args.artifact_root / artifact["path"], artifact["sha256"]),
            ("image", model, sha),
            ("mapping", mapping, digest(mapping)),
            ("objdump", args.objdump, BINARIES["llvm-objdump"]),
            ("nm", args.nm, BINARIES["llvm-nm"]),
        ):
            command.extend([f"--{label}", path, f"--{label}-sha256", pin])
        subprocess.run(command, check=True)
    return records


def validate(job, args, manifest, name, prior=()):
    driver, section, vectors = LEAVES[name]
    isa = args.isa
    suffix, namespace, image_name = model_info(driver, isa)
    prefix = f"Quic.{name}.{namespace}"
    module = module_name(name, suffix)
    expected, proof = expected_module(name, suffix), "Proofs." + module
    function = symbol(name)
    require(requirements(REVIEW, function, section) == requirements(args.current, function, section),
            f"changed requirements for {function}")
    doc = {"Room": "models/quic-room", "CheckAddr": "models/quic-check-addr",
           "Conn": "formal/quic-lookups", "Stream": "formal/quic-lookups",
           "AppPending": "models/quic-app-pending",
           "CCLost": "models/quic-cc-lost", "CCAckedRFC": "models/quic-cc-acked-rfc"}.get(
        name, "formal/" + function.replace("_", "-"))
    if name in winsock.WINDOWS_ONLY:
        doc = "formal/windows-counter" if name == "ShellNow" else "formal/windows-winsock"
    if name == "ShellFcntl":
        doc = "formal/macos-fcntl"
    if name in ("ShellClock", "ShellWait"):
        doc = "formal/shell-time"
    if name in time_check.UDP:
        doc = "formal/shell-udp"
    if name == "ShellBind":
        doc = "formal/shell-bind"
    inputs = [f"docs/{doc}.md", "include/quic.inc", "lean/Imports/ethlib.lock.json"]
    if name in ("ShellClock", "ShellWait"):
        inputs.extend(["tests/runner/shell-time-vectors.py", "tests/runner/shell_time_vectors.c"])
    if name in time_check.UDP:
        inputs.extend(["tests/runner/shell-time-vectors.py", "tests/runner/shell_udp_vectors.c"])
    if name == "ShellBind":
        inputs.extend(["tests/runner/shell-time-vectors.py", "tests/runner/shell_bind_vectors.c"])
    if name == "ShellClose":
        inputs.extend(["tests/runner/shell-close-vectors.py", "tests/runner/shell_close_vectors.c"])
    if name == "ShellFcntl":
        inputs.extend(["tests/runner/fcntl-vectors.py", "tests/runner/fcntl_vectors.c"])
    if name in winsock.WINDOWS_ONLY:
        inputs.extend(["tests/runner/winsock-vectors.py", "tests/runner/winsock_vectors.c"])
    if driver in (ring_free, elicit, reset_acked, admission, space) or name in REGISTERED:
        inputs.append("include/state.inc")
    if name in ("Conn", "Stream"):
        inputs.extend(["tests/runner/slot.c", "tests/verification/check_lookup_linux.sh"])
    if name == "ConnDeadline":
        inputs.extend(["tests/runner/conn_deadline.c", "tests/verification/check_conn_deadline_linux.sh"])
    if name == "OnClose":
        inputs.extend(["tests/runner/on_close.c", "tests/verification/check_on_close_linux.sh"])
    if name == "OnStreamClose":
        inputs.extend(["tests/runner/stream_close.c", "tests/verification/check_stream_close_linux.sh"])
    if name == "StreamLost":
        inputs.extend(["tests/verification/QuicStreamLostVectors.lean",
                       "tests/verification/quic_stream_lost_vectors.c",
                       "tests/verification/check_stream_lost_linux.sh"])
    if name == "HistoryReserve":
        inputs.extend(["tests/verification/QuicHistoryReserveVectors.lean",
                       "tests/verification/quic_history_reserve_vectors.c",
                       "tests/verification/check_history_reserve_linux.sh"])
    if name == "DropSpaceRecords":
        inputs.extend(["tests/verification/QuicDropSpaceRecordsVectors.lean",
                       "tests/runner/drop_space_records_image_vectors.c"])
    if name == "OnStreamWrite":
        inputs.extend(["tests/verification/quic_on_stream_write_vectors.c", "tests/verification/check_on_stream_write_linux.sh"])
    if name == "RecordSent":
        inputs.extend(["tests/verification/quic_record_sent_vectors.c", "tests/verification/check_record_sent_linux.sh"])
    if name == "CertSpki":
        inputs.extend(["tests/verification/quic_cert_spki_vectors.c", "tests/verification/check_cert_spki_linux.sh"])
    if name == "CryptoOut":
        inputs.extend(["tests/verification/quic_crypto_out_vectors.c", "tests/verification/check_crypto_out_linux.sh"])
    if name == "TPRead":
        inputs.extend(["tests/verification/QuicTPReadReferenceVectors.lean",
                       "tests/verification/quic_tp_read_vectors.c",
                       "tests/verification/check_tp_read_linux.sh",
                       "tests/verification/check_tp_read_linked.py",
                       "tests/verification/check_tp_read_linked_vectors.py",
                       "tests/verification/tp_linked_core.py"])
    if name == "StreamFrame":
        inputs.extend(["tests/verification/QuicStreamFrameReferenceVectors.lean",
                       "tests/verification/quic_stream_frame_vectors.c",
                       "tests/verification/check_stream_frame_linux.sh",
                       "tests/verification/check_stream_frame_linked.py",
                       "tests/verification/check_stream_frame_linked_vectors.py",
                       "tests/verification/tp_linked_core.py"])
    if name == "StreamOut":
        inputs.extend(["tests/verification/QuicStreamOutReferenceVectors.lean",
                       "tests/verification/quic_stream_out_vectors.c",
                       "tests/verification/check_stream_out_linux.sh",
                       "tests/verification/check_stream_out_linked.py",
                       "tests/verification/check_stream_out_linked_vectors.py",
                       "tests/verification/tp_linked_core.py"])
    if name == "StreamTell":
        inputs.extend(["tests/verification/QuicStreamTellReferenceVectors.lean",
                       "tests/verification/quic_stream_tell_vectors.c",
                       "tests/verification/check_stream_tell_linux.sh",
                       "tests/verification/check_stream_tell_linked.py",
                       "tests/verification/check_stream_tell_linked_vectors.py",
                       "tests/verification/tp_linked_core.py"])
    if name == "TlsHash":
        inputs.extend(["tests/verification/QuicTlsHashReferenceVectors.lean",
                       "tests/verification/quic_tls_hash_vectors.c",
                       "tests/verification/check_tls_hash_linux.sh",
                       "tests/verification/check_tls_hash_linked.py",
                       "tests/verification/check_tls_hash_linked_vectors.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "Reseed":
        inputs.extend(["tests/verification/QuicReseedReferenceVectors.lean",
                       "tests/verification/quic_reseed_vectors.c",
                       "tests/verification/check_reseed_linux.sh",
                       "tests/verification/check_reseed_linked.py",
                       "tests/verification/check_reseed_linked_vectors.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "Random":
        inputs.extend(["tests/verification/QuicRandomReferenceVectors.lean",
                       "tests/verification/quic_random_vectors.c",
                       "tests/verification/check_random_linux.sh",
                       "tests/verification/check_random_linked.py",
                       "tests/verification/check_random_linked_vectors.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "HkdfExtract":
        inputs.extend(["tests/verification/QuicHkdfExtractReferenceVectors.lean",
                       "tests/verification/quic_hkdf_extract_vectors.c",
                       "tests/verification/check_hkdf_extract_linux.sh",
                       "tests/verification/check_hkdf_extract_linked.py",
                       "tests/verification/check_hkdf_extract_linked_vectors.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/check_zero_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "ExpandLabel":
        inputs.extend(["tests/verification/QuicExpandLabelReferenceVectors.lean",
                       "tests/verification/quic_expand_label_vectors.c",
                       "tests/verification/check_expand_label_linux.sh",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_expand_label_linked_vectors.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "DeriveSecret":
        inputs.extend(["tests/verification/QuicDeriveSecretReferenceVectors.lean",
                       "tests/verification/quic_derive_secret_vectors.c",
                       "tests/verification/check_derive_secret_linux.sh",
                       "tests/verification/check_derive_secret_linked.py",
                       "tests/verification/check_derive_secret_linked_vectors.py",
                       "tests/verification/check_tls_hash_linked.py",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "DeriveKeys":
        inputs.extend(["tests/verification/QuicDeriveKeysReferenceVectors.lean",
                       "tests/verification/quic_derive_keys_vectors.c",
                       "tests/verification/check_derive_keys_linux.sh",
                       "tests/verification/check_derive_keys_linked.py",
                       "tests/verification/check_derive_keys_linked_vectors.py",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "InstallKeys":
        inputs.extend(["tests/verification/QuicInstallKeysReferenceVectors.lean",
                       "tests/verification/quic_install_keys_vectors.c",
                       "tests/verification/check_install_keys_linux.sh",
                       "tests/verification/check_install_keys_linked.py",
                       "tests/verification/check_install_keys_linked_vectors.py",
                       "tests/verification/check_derive_keys_linked.py",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "NextRxKeys":
        inputs.extend(["tests/verification/QuicNextRxKeysReferenceVectors.lean",
                       "tests/verification/quic_next_rx_keys_vectors.c",
                       "tests/verification/check_next_rx_keys_linux.sh",
                       "tests/verification/check_next_rx_keys_linked.py",
                       "tests/verification/check_next_rx_keys_linked_vectors.py",
                       "tests/verification/check_derive_keys_linked.py",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "AppKeys":
        inputs.extend(["tests/verification/QuicAppKeysReferenceVectors.lean",
                       "tests/verification/quic_app_keys_vectors.c",
                       "tests/verification/check_app_keys_linux.sh",
                       "tests/verification/check_app_keys_linked.py",
                       "tests/verification/check_app_keys_linked_vectors.py",
                       "tests/verification/check_next_rx_keys_linked.py",
                       "tests/verification/check_install_keys_linked.py",
                       "tests/verification/check_derive_secret_linked.py",
                       "tests/verification/check_tls_hash_linked.py",
                       "tests/verification/check_derive_keys_linked.py",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "KeyUpdate":
        inputs.extend(["tests/verification/QuicKeyUpdateReferenceVectors.lean",
                       "tests/verification/quic_key_update_vectors.c",
                       "tests/verification/check_key_update_linux.sh",
                       "tests/verification/check_key_update_linked.py",
                       "tests/verification/check_key_update_linked_vectors.py",
                       "tests/verification/check_next_rx_keys_linked.py",
                       "tests/verification/check_derive_keys_linked.py",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "InitialInstall":
        inputs.extend(["tests/verification/QuicInitialInstallReferenceVectors.lean",
                       "tests/verification/quic_initial_install_vectors.c",
                       "tests/verification/check_initial_install_linux.sh",
                       "tests/verification/check_initial_install_linked.py",
                       "tests/verification/check_initial_install_linked_vectors.py",
                       "tests/verification/check_initial_derive_linked.py",
                       "tests/verification/check_derive_keys_linked.py",
                       "tests/verification/check_hkdf_extract_linked.py",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "Unprotect":
        inputs.extend(["tests/verification/QuicUnprotectReferenceVectors.lean",
                       "tests/verification/quic_unprotect_vectors.c",
                       "tests/verification/check_unprotect_linux.sh",
                       "tests/verification/check_unprotect_linked.py",
                       "tests/verification/check_unprotect_linked_vectors.py",
                       "tests/verification/check_hp_core_linked.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/check_mask_header_baseline_linked.py",
                       "tests/verification/check_aes_dependency.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/aes-ctr-dependency.md", "platform/deps.sh"])
    if name == "HpCore":
        inputs.extend(["tests/verification/QuicHpMaskReferenceVectors.lean",
                       "tests/verification/quic_hp_mask_vectors.c",
                       "tests/verification/check_hp_mask_linux.sh",
                       "tests/verification/check_hp_core_linked.py",
                       "tests/verification/check_hp_mask_linked_vectors.py",
                       "tests/verification/check_aes_dependency.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/aes-ctr-dependency.md", "platform/deps.sh"])
    if name == "InitialKeys":
        inputs.extend(["tests/verification/QuicInitialKeysReferenceVectors.lean",
                       "tests/verification/quic_initial_keys_vectors.c",
                       "tests/verification/check_initial_keys_linux.sh",
                       "tests/verification/check_initial_keys_linked.py",
                       "tests/verification/check_initial_keys_linked_vectors.py",
                       "tests/verification/check_initial_derive_linked.py",
                       "tests/verification/check_derive_keys_linked.py",
                       "tests/verification/check_hkdf_extract_linked.py",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "InitialDerive":
        inputs.extend(["tests/verification/QuicInitialDeriveReferenceVectors.lean",
                       "tests/verification/quic_initial_derive_vectors.c",
                       "tests/verification/check_initial_derive_linux.sh",
                       "tests/verification/check_initial_derive_linked.py",
                       "tests/verification/check_initial_derive_linked_vectors.py",
                       "tests/verification/check_derive_keys_linked.py",
                       "tests/verification/check_hkdf_extract_linked.py",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "OnFin":
        inputs.extend(["tests/verification/QuicOnFinReferenceVectors.lean",
                       "tests/verification/quic_on_fin_vectors.c",
                       "tests/verification/check_on_fin_linux.sh",
                       "tests/verification/check_on_fin_linked.py",
                       "tests/verification/check_on_fin_linked_vectors.py",
                       "tests/verification/check_finished_mac_linked.py",
                       "tests/verification/check_tls_hash_linked.py",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "FinMessage":
        inputs.extend(["tests/verification/QuicFinMessageReferenceVectors.lean",
                       "tests/verification/quic_fin_message_vectors.c",
                       "tests/verification/check_fin_message_linux.sh",
                       "tests/verification/check_fin_message_linked.py",
                       "tests/verification/check_fin_message_linked_vectors.py",
                       "tests/verification/check_finished_mac_linked.py",
                       "tests/verification/check_tls_hash_linked.py",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "FinishedMac":
        inputs.extend(["tests/verification/QuicFinishedMacReferenceVectors.lean",
                       "tests/verification/quic_finished_mac_vectors.c",
                       "tests/verification/check_finished_mac_linux.sh",
                       "tests/verification/check_finished_mac_linked.py",
                       "tests/verification/check_finished_mac_linked_vectors.py",
                       "tests/verification/check_tls_hash_linked.py",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "MaybeKeyUpdate":
        inputs.extend(["tests/verification/QuicMaybeKeyUpdateReferenceVectors.lean",
                       "tests/verification/quic_maybe_key_update_vectors.c",
                       "tests/verification/check_maybe_key_update_linux.sh",
                       "tests/verification/check_maybe_key_update_linked.py",
                       "tests/verification/check_maybe_key_update_linked_vectors.py",
                       "tests/verification/check_timer_calls.py",
                       "tests/verification/check_key_update_linked.py",
                       "tests/verification/check_next_rx_keys_linked.py",
                       "tests/verification/check_derive_keys_linked.py",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "HandshakeKeys":
        inputs.extend(["tests/verification/QuicHandshakeKeysReferenceVectors.lean",
                       "tests/verification/quic_handshake_keys_vectors.c",
                       "tests/verification/check_handshake_keys_linux.sh",
                       "tests/verification/check_handshake_keys_linked.py",
                       "tests/verification/check_handshake_keys_linked_vectors.py",
                       "tests/verification/check_hkdf_extract_linked.py",
                       "tests/verification/check_zero_linked.py",
                       "tests/verification/check_install_keys_linked.py",
                       "tests/verification/check_derive_secret_linked.py",
                       "tests/verification/check_tls_hash_linked.py",
                       "tests/verification/check_derive_keys_linked.py",
                       "tests/verification/check_expand_label_linked.py",
                       "tests/verification/check_hkdf_dependency.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/hkdf-dependency.md", "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "SendVN":
        inputs.extend(["tests/verification/QuicSendVNReferenceVectors.lean",
                       "tests/verification/quic_send_vn_vectors.c",
                       "tests/verification/check_send_vn_linux.sh",
                       "tests/verification/check_send_vn_linked.py",
                       "tests/verification/check_send_vn_linked_vectors.py",
                       "tests/verification/check_random_linked.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "PeerIDOk":
        inputs.extend(["tests/verification/QuicPeerIDOkReferenceVectors.lean",
                       "tests/verification/quic_peer_id_ok_vectors.c",
                       "tests/verification/check_peer_id_ok_linux.sh",
                       "tests/verification/check_peer_id_ok_linked.py",
                       "tests/verification/check_peer_id_ok_linked_vectors.py",
                       "tests/verification/check_comparison_wrappers.py",
                       "tests/verification/check_copy_linked.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "MessageHash":
        inputs.extend(["tests/verification/QuicMessageHashReferenceVectors.lean",
                       "tests/verification/quic_message_hash_vectors.c",
                       "tests/verification/check_message_hash_linux.sh",
                       "tests/verification/check_message_hash_linked.py",
                       "tests/verification/check_message_hash_linked_vectors.py",
                       "tests/verification/tls_linked_core.py",
                       "docs/models/sha256-dependency.md", "platform/deps.sh"])
    if name == "FrameAck":
        inputs.extend(["tests/verification/QuicFrameAckReferenceVectors.lean",
                       "tests/verification/quic_frame_ack_vectors.c",
                       "tests/verification/check_frame_ack_linux.sh",
                       "tests/verification/check_frame_ack_linked.py",
                       "tests/verification/check_frame_ack_linked_vectors.py",
                       "tests/verification/tp_linked_core.py"])
    if name == "OnAck":
        inputs.extend(["tests/verification/QuicOnAckReferenceVectors.lean",
                       "tests/verification/quic_on_ack_vectors.c",
                       "tests/verification/check_on_ack_linux.sh",
                       "tests/verification/check_on_ack_linked.py",
                       "tests/verification/check_on_ack_linked_vectors.py",
                       "tests/verification/tp_linked_core.py"])
    if name == "ConnTell":
        inputs.extend(["tests/verification/QuicConnTellReferenceVectors.lean",
                       "tests/verification/quic_conn_tell_vectors.c",
                       "tests/verification/check_conn_tell_linux.sh",
                       "tests/verification/check_conn_tell_linked.py",
                       "tests/verification/check_conn_tell_linked_vectors.py",
                       "tests/verification/tp_linked_core.py"])
    if name == "PacketBuild":
        inputs.extend(["tests/verification/QuicPacketBuildReferenceVectors.lean",
                       "tests/verification/quic_packet_build_vectors.c",
                       "tests/verification/check_packet_build_linux.sh",
                       "tests/verification/check_packet_build_linked.py",
                       "tests/verification/check_packet_build_linked_vectors.py",
                       "tests/verification/tp_linked_core.py"])
    if name == "FramesOut":
        inputs.extend(["tests/verification/QuicFramesOutReferenceVectors.lean",
                       "tests/verification/quic_frames_out_vectors.c",
                       "tests/verification/check_frames_out_linux.sh",
                       "tests/verification/check_frames_out_linked.py",
                       "tests/verification/check_frames_out_linked_vectors.py",
                       "tests/verification/tp_linked_core.py"])
    if name == "AppFrames":
        inputs.extend(["tests/verification/QuicAppFramesReferenceVectors.lean",
                       "tests/verification/quic_app_frames_vectors.c",
                       "tests/verification/check_app_frames_linux.sh",
                       "tests/verification/check_app_frames_linked.py",
                       "tests/verification/check_app_frames_linked_vectors.py",
                       "tests/verification/tp_linked_core.py"])
    if name == "OnClientHello":
        inputs.extend(["tests/verification/QuicOnClientHelloReferenceVectors.lean",
                       "tests/verification/quic_on_client_hello_vectors.c",
                       "tests/verification/check_on_client_hello_linux.sh",
                       "tests/verification/check_on_client_hello_linked.py",
                       "tests/verification/check_on_client_hello_linked_vectors.py",
                       "tests/verification/tp_linked_core.py"])
    if name == "OnEE":
        inputs.extend(["tests/verification/QuicOnEEReferenceVectors.lean",
                       "tests/verification/quic_on_ee_vectors.c",
                       "tests/verification/check_on_ee_linux.sh",
                       "tests/verification/check_on_ee_linked.py",
                       "tests/verification/check_on_ee_linked_vectors.py",
                       "tests/verification/tp_linked_core.py"])
    if name == "TPWrite":
        inputs.extend(["tests/verification/QuicTPWriteReferenceVectors.lean",
                       "tests/verification/quic_tp_write_vectors.c",
                       "tests/verification/check_tp_write_linux.sh",
                       "tests/verification/check_tp_write_linked_vectors.py",
                       "tests/verification/tp_linked_core.py"])
    if name == "AckFrame":
        inputs.extend(["tests/verification/quic_ack_frame_vectors.c", "tests/verification/check_ack_frame_linux.sh"])
    if name == "OnLossTimer":
        inputs.extend(["tests/verification/quic_on_loss_timer_vectors.c", "tests/verification/check_on_loss_timer_linux.sh"])
    if name == "FrameNewCid":
        inputs.extend(["tests/verification/quic_frame_new_cid_vectors.c", "tests/verification/check_frame_new_cid_linux.sh"])
    if name == "OnCR":
        inputs.extend(["tests/verification/quic_on_cr_vectors.c", "tests/verification/check_on_cr_linux.sh"])
    if name == "FrameStream":
        inputs.extend(["tests/verification/quic_stream_frame_fixture.h", "tests/verification/quic_frame_stream_vectors.c", "tests/verification/check_frame_stream_linux.sh"])
    if name == "OnStreamFrame":
        inputs.extend(["tests/verification/quic_stream_frame_fixture.h", "tests/verification/quic_on_stream_frame_vectors.c", "tests/verification/check_on_stream_frame_linux.sh"])
    if name == "SegmentAdd":
        inputs.extend(["tests/verification/quic_segment_add_vectors.c", "tests/verification/check_segment_add_linux.sh"])
    if name == "CertExts":
        inputs.extend(["tests/verification/quic_cert_exts_vectors.c", "tests/verification/check_cert_exts_linux.sh"])
    if name == "DerTime":
        inputs.extend(["tests/verification/quic_der_time_vectors.c", "tests/verification/check_der_time_linux.sh"])
    if name == "FrameClose":
        inputs.extend(["tests/verification/quic_frame_close_vectors.c", "tests/verification/check_frame_close_linux.sh"])
    if name in ("OnResetStream", "OnStopSending", "OnMaxStreamData", "PeerStream"):
        inputs.extend(["tests/verification/quic_peer_stream_vectors.c", "tests/verification/check_peer_stream_linux.sh"])
    if name == "OnOpenStream":
        inputs.extend(["tests/verification/quic_on_open_stream_vectors.c", "tests/verification/check_on_open_stream_linux.sh"])
    if name == "StreamNew":
        inputs.extend(["tests/verification/quic_stream_new_vectors.c", "tests/verification/check_stream_new_linux.sh"])
    if name in ("StreamFree", "ConnFree"):
        inputs.extend(["tests/verification/quic_conn_free_vectors.c", "tests/verification/check_conn_free_linux.sh"])
    if name in ("StreamAdvance", "StreamDrop", "StreamResetLocal", "OnStreamReset"):
        inputs.extend(["tests/runner/stream_drop.c", "tests/verification/stream_drop_linux.sh"])
    if name in ("RecordGone", "RefLost", "RefAcked", "StreamAcked"):
        inputs.extend(["tests/runner/stream_ack_ranges.c", "tests/verification/check_stream_lost_linux.sh",
                       "tests/verification/quic_stream_lost_vectors.c"])
    if name == "CheckEvent":
        inputs.extend(["tests/runner/check_event.c", "tests/verification/check_event_linux.sh"])
    if name == "V3":
        inputs.extend(["tests/runner/v3.c", "tests/verification/check_v3_linux.sh"])
    if name == "V2":
        inputs.append("tests/runner/v2_image_vectors.c")
    if name == "CvPut":
        inputs.append("tests/runner/cv_put_image_vectors.c")
    if name == "TPInt":
        inputs.extend(["tests/runner/tp_int_linux.c", "tests/generator/tp_int.py", "tests/runner/tp-int-linux.sh"])
    if name == "SetLossTimer":
        inputs.append("tests/runner/set_loss_timer_linux.c")
    if name == "StateSize":
        inputs.append("tests/runner/state_size_image_vectors.c")
    if name == "HeapAlloc":
        inputs.extend(["tests/verification/QuicHeapAllocVectors.lean", "tests/runner/heap_alloc_image_vectors.c"])
    if name in slots.CHECKS or name == "ConnFindODCID":
        inputs.append(f"tests/runner/lean/Quic{name}Vectors.lean")
    if name in ("Confirm", "HandshakeComplete", "DiscardSpace"):
        inputs.extend(["tests/runner/discard-space-linux.sh", "tests/runner/discard_space_linux.c"])
    if name == "DetectLoss":
        inputs.extend(["tests/generator/detect_loss.py", "tests/runner/detect-loss-linux.sh",
                       "tests/runner/detect_loss_linux.c"])
    if name == "RecordGone":
        inputs.append("tests/verification/QuicRecordGoneVectors.lean")
    if vectors:
        inputs.append(f"tests/lean/Quic{name}Vectors.lean")
    if name == "IdleReset":
        inputs.append("tests/verification/QuicIdleResetVectors.lean")
    for rel in inputs:
        require(digest(REVIEW / rel) == digest(args.current / rel), f"changed {rel}")
    job.build(expected, expected=True)
    if name == "RecordGone":
        job.run("lean", REVIEW / "tests/verification/QuicRecordGoneVectors.lean")
    if name == "IdleReset":
        job.run("lean", "--run", HERE / "QuicIdleResetVectors.lean")
    if name == "ConnFindODCID":
        job.run("lean", REVIEW / "tests/runner/lean/QuicConnFindODCIDVectors.lean")
    if name in slots.CHECKS:
        job.run("lean", "--run", REVIEW / f"tests/runner/lean/Quic{name}Vectors.lean")
    if vectors and driver is certificates:
        job.run("lean", "--run", REVIEW / f"tests/lean/Quic{name}Vectors.lean")
    elif vectors:
        job.run("lean", REVIEW / f"tests/lean/Quic{name}Vectors.lean")
    placements = None
    if name in winsock.WINDOWS_ONLY:
        model, placements = winsock.extract_check(job, args, manifest, expected, name)
    elif name == "ShellBind":
        model, placements = bind_check.extract_check(job, args, manifest, expected)
    elif name in ("ShellClock", "ShellWait") or name in time_check.UDP:
        model, placements = time_check.extract_check(job, args, manifest, expected, name)
    elif name == "ShellClose":
        model, placements = close_check.extract_check(job, args, manifest, expected, name)
    elif name == "ShellFcntl":
        model, placements = fcntl_check.extract_check(job, args, manifest, expected, name)
    elif driver is space:
        model = job.out / "Space.bin"
        extract = job.out / "SpaceImage.lean"
        extract.write_text(f'import {expected}\n#eval IO.FS.writeBinFile "{model.name}" '
                           f'⟨(Quic.Space.Registered.image .{image_name}).toArray⟩\n')
        job.run("lean", extract)
    elif driver is admission:
        model = admission.extract(job, expected, prefix, manifest, isa)
        placements = admission.placements(args, manifest, model)
    elif name in ("ShellInit", "ShellAddress", "ShellSockaddr"):
        model, placements = shell.extract_check(job, args, manifest, expected, prefix, name)
    elif name == "StreamFrame":
        model, registrations = stream_frame.extract(job, isa)
        placements = stream_frame.check(args, manifest, model, registrations, prior)
    elif name == "StreamOut":
        model, registrations = stream_out.extract(job, isa)
        placements = stream_out.check(args, manifest, model, registrations, prior)
    elif name == "StreamTell":
        model, registrations = stream_tell.extract(job, isa)
        placements = stream_tell.check(args, manifest, model, registrations, prior)
    elif name == "TlsHash":
        model, registrations = tls_hash.extract(job, isa)
        placements = tls_hash.check(args, manifest, model, registrations)
    elif name == "HkdfExtract":
        model, registrations = hkdf_extract.extract(job, isa)
        placements = hkdf_extract.check(args, manifest, model, registrations, prior)
    elif name == "ExpandLabel":
        model, registrations = expand_label.extract(job, isa)
        placements = expand_label.check(args, manifest, model, registrations, prior)
    elif name == "DeriveSecret":
        model, registrations = derive_secret.extract(job, isa)
        placements = derive_secret.check(args, manifest, model, registrations, prior)
    elif name == "DeriveKeys":
        model, registrations = derive_keys.extract(job, isa)
        placements = derive_keys.check(args, manifest, model, registrations, prior)
    elif name == "InstallKeys":
        model, registrations = install_keys.extract(job, isa)
        placements = install_keys.check(args, manifest, model, registrations, prior)
    elif name == "NextRxKeys":
        model, registrations = next_rx_keys.extract(job, isa)
        placements = next_rx_keys.check(args, manifest, model, registrations, prior)
    elif name == "AppKeys":
        model, registrations = app_keys.extract(job, isa)
        placements = app_keys.check(args, manifest, model, registrations, prior)
    elif name == "KeyUpdate":
        model, registrations = key_update.extract(job, isa)
        placements = key_update.check(args, manifest, model, registrations, prior)
    elif name == "InitialInstall":
        model, registrations = initial_install.extract(job, isa)
        placements = initial_install.check(args, manifest, model, registrations, prior)
    elif name == "Unprotect":
        model, registrations = unprotect.extract(job, isa)
        placements = unprotect.check(args, manifest, model, registrations, prior)
    elif name == "HpCore":
        model, registrations = hp_core.extract(job, isa)
        placements = hp_core.check(args, manifest, model, registrations)
    elif name == "InitialKeys":
        model, registrations = initial_keys.extract(job, isa)
        placements = initial_keys.check(args, manifest, model, registrations, prior)
    elif name == "InitialDerive":
        model, registrations = initial_derive.extract(job, isa)
        placements = initial_derive.check(args, manifest, model, registrations, prior)
    elif name == "OnFin":
        model, registrations = on_fin.extract(job, isa)
        placements = on_fin.check(args, manifest, model, registrations, prior)
    elif name == "FinMessage":
        model, registrations = fin_message.extract(job, isa)
        placements = fin_message.check(args, manifest, model, registrations, prior)
    elif name == "FinishedMac":
        model, registrations = finished_mac.extract(job, isa)
        placements = finished_mac.check(args, manifest, model, registrations, prior)
    elif name == "MaybeKeyUpdate":
        model, registrations = maybe_key_update.extract(job, isa)
        placements = maybe_key_update.check(args, manifest, model, registrations, prior)
    elif name == "HandshakeKeys":
        model, registrations = handshake_keys.extract(job, isa)
        placements = handshake_keys.check(args, manifest, model, registrations, prior)
    elif name == "SendVN":
        model, registrations = send_vn.extract(job, isa)
        placements = send_vn.check(args, manifest, model, registrations, prior)
    elif name == "PeerIDOk":
        model, registrations = peer_id_ok.extract(job, isa)
        placements = peer_id_ok.check(args, manifest, model, registrations, prior)
    elif name == "Random":
        model, registrations = random_draw.extract(job, isa)
        placements = random_draw.check(args, manifest, model, registrations, prior)
    elif name == "Reseed":
        model, registrations = reseed.extract(job, isa)
        placements = reseed.check(args, manifest, model, registrations)
    elif name == "MessageHash":
        model, registrations = message_hash.extract(job, isa)
        placements = message_hash.check(args, manifest, model, registrations, prior)
    elif name == "FrameAck":
        model, registrations = frame_ack.extract(job, isa)
        placements = frame_ack.check(args, manifest, model, registrations, prior)
    elif name == "OnAck":
        model, registrations = on_ack.extract(job, isa)
        placements = on_ack.check(args, manifest, model, registrations, prior)
    elif name == "ConnTell":
        model, registrations = conn_tell.extract(job, isa)
        placements = conn_tell.check(args, manifest, model, registrations, prior)
    elif name == "PacketBuild":
        model, registrations = packet_build.extract(job, isa)
        placements = packet_build.check(args, manifest, model, registrations, prior)
    elif name == "FramesOut":
        model, registrations = frames_out.extract(job, isa)
        placements = frames_out.check(args, manifest, model, registrations, prior)
    elif name == "AppFrames":
        model, registrations = app_frames.extract(job, isa)
        placements = app_frames.check(args, manifest, model, registrations, prior)
    elif name == "OnClientHello":
        model, registrations = on_client_hello.extract(job, isa)
        placements = on_client_hello.check(args, manifest, model, registrations, prior)
    elif name == "OnEE":
        model, registrations = on_ee.extract(job, isa)
        placements = on_ee.check(args, manifest, model, registrations, prior)
    elif name == "TPRead":
        model, registrations = tp_read.extract(job, isa)
        placements = tp_read.check(args, manifest, model, registrations, prior)
    elif name in REGISTERED and driver is not nonce:
        extracted = extract_sites(job, driver, expected, prefix, image_name, isa)
        model = extracted[0]
        placements = check_sites(args, manifest, driver, prefix, extracted)
    else:
        model = job.out / f"{name}.bin"
        extract = job.out / "Extract.lean"
        extract.write_text(f'import {expected}\n#eval IO.FS.writeBinFile "{model.name}" '
                           f'⟨{prefix}.{image_name}.toArray⟩\n')
        if driver in (elicit, reset_acked):
            with extract.open("a") as f:
                for target in manifest["artifacts"]:
                    profile = driver.PROFILE[target]
                    f.write(f'#eval IO.FS.writeFile "{name}-{target}.txt" (reprStr '
                            f'(Quic.{name}.Registered.incoming .{profile}))\n')
        if driver is nonce:
            with extract.open("a") as f:
                for target in manifest["artifacts"]:
                    f.write(f'#eval IO.FS.writeFile "{name}-{target}.txt" (reprStr '
                            f'(Quic.Nonce.Registered.fetchSites .{driver.MODELS[isa][3]}))\n')
        job.run("lean", extract)
    systems = systems_for(name, isa)
    require(digest(model) == image_digest(name, isa, systems[0]), "reviewed model image mismatch")
    records = bind(args, manifest, name, driver, prefix, model, placements)
    require(sorted(r["os"] for r in records) == sorted(systems), "incomplete target set")
    if driver is space:
        witness = job.out / "SpaceCalls.lean"
        witness.write_text(space.lean_binding({r["os"] + "-" + isa: r["placement"] for r in records}))
        job.run("lean", witness)
    job.build(proof)
    for record in records:
        job.run("lean", "--run", REVIEW / "tests/runner/lean/CheckScoped.lean", proof, expected,
                record["theorem"], record["expected"])
    print(f"PASS exact statements and axiom closure {proof}", flush=True)
    return proof, records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("current", "imports", "lean-bin", "llvm", "artifact-root", "output"):
        parser.add_argument("--" + key, required=True, type=lambda s: Path(s).resolve())
    for key in ("source", "review", "run", "attempt"):
        parser.add_argument("--" + key, required=True)
    parser.add_argument("--isa", required=True, choices=put24.MODELS)
    args = parser.parse_args()
    for value in (args.source, args.review):
        require(re.fullmatch("[0-9a-f]{40}", value), "invalid commit id")
    args.objdump, args.nm = args.llvm / "llvm-objdump", args.llvm / "llvm-nm"
    for tool in (args.objdump, args.nm):
        require(digest(tool) == BINARIES[tool.name], "unexpected LLVM binary")
    manifests = {}
    for name in LEAVES:
        if boundary(name) in manifests:
            continue
        artifacts = {}
        for target in sorted(put24.TARGETS):
            system, isa = target.split("-")
            if isa != args.isa:
                continue
            binary = artifact_name(name, system)
            path = args.artifact_root / target / binary
            require(path.is_file() and not path.is_symlink(), f"missing linked artifact {path}")
            artifacts[target] = dict(path=f"{target}/{binary}", sha256=digest(path), size=path.stat().st_size)
        manifests[boundary(name)] = dict(source_commit=args.source, artifacts=artifacts, tools=BINARIES)
    with tempfile.TemporaryDirectory() as temp:
        job = Replay(Path(temp), REVIEW, args.current, args.imports, args.lean_bin)
        records = []
        proofs = []
        require(LEAVES.keys() == IMAGES.keys(), "inconsistent registration")
        for name in LEAVES:
            manifest = manifests[boundary(name)]
            if name in NATIVE_SYSTEM:
                # A newly ported implementation cannot inherit another OS's proof.
                target = NATIVE_SYSTEM[name] + "-" + args.isa
                for key, info in manifest["artifacts"].items():
                    if key != target:
                        labels = subprocess.check_output(
                            [args.objdump, "-d", args.artifact_root / info["path"]], text=True)
                        require(not re.search(rf"<_?{symbol(name)}(?:>|\+)", labels),
                                f"unexpected native helper on {key}")
                if not systems_for(name, args.isa):
                    continue
                manifest = dict(manifest, artifacts={key: info for key, info in manifest["artifacts"].items()
                                                     if key == target})
            proof, targets = validate(job, args, manifest, name, records)
            proofs.append(proof)
            for entry in targets:
                if name == "ShellBind":
                    bind_check.check_placement(entry, records)
                elif name in time_check.UDP:
                    time_check.check_placement(name, entry)
                    child = time_check.UDP[name][0]
                    callee, = [r for r in records if r["function"] == child and r["os"] == entry["os"]]
                    time_check.check_address(name, entry, callee)
                elif name in ("ShellClock", "ShellWait"):
                    time_check.check_placement(name, entry)
                    if entry["os"] == "windows":
                        callee, = [r for r in records if r["function"] == "quic_shell_now"]
                        time_check.check_counter(entry, callee)
                elif entry["function"] in WRAPPERS:
                    callee, = [r for r in records if r["function"] == "quic_equal" and r["os"] == entry["os"]]
                    check_callee(entry, callee)
                elif entry["function"] in nested.CALLEES:
                    nested.check_callee(entry, records)
                elif entry["function"] == buffers.WRAPPER:
                    leaf, = [r for r in records if r["function"] == buffers.LEAF and r["os"] == entry["os"]]
                    buffers.check_callee(entry, leaf)
                elif entry["function"] == receiver.SYMBOL:
                    receiver.check_callees(entry, records)
                elif entry["function"] in transitions.CALLERS:
                    callee, = [r for r in records if r["function"] == transitions.TIMER and r["os"] == entry["os"]]
                    transitions.check_callee(entry, callee)
                elif entry["function"] in timers.SYMBOLS:
                    callee, = [r for r in records if r["function"] == timers.PTO and r["os"] == entry["os"]]
                    timers.check_callee(entry, callee)
                elif entry["function"] == admission.GATE:
                    callee, = [r for r in records if r["function"] == admission.RING and r["os"] == entry["os"]]
                    admission.check_callee(entry, callee)
            records.extend(targets)
        # Replay the union in one empty kernel. The ISA dependencies are
        # shared, while each theorem's provider and type were checked above.
        combined = job.out / "RegisteredProofs.lean"
        combined.write_text("".join(f"import {module}\n" for module in proofs))
        job.run("lean", "-o", "RegisteredProofs.olean", combined.name)
        job.run("leanchecker", "--fresh", "RegisteredProofs")
        print(f"PASS fresh kernel for {len(proofs)} proof modules", flush=True)
        evidence = dict(source=args.source, review=args.review, run=args.run, attempt=args.attempt,
                        isa=args.isa, records=records, modules=job.sources, tools=BINARIES, models=MODELS)
    with args.output.open("x") as f:
        json.dump(evidence, f, indent=2, sort_keys=True)
    print(f"PASS {args.isa} checked {len(records)} target-qualified equal statements")


if __name__ == "__main__":
    main()
