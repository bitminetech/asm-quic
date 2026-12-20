import Proofs.QuicStreamOutRISCV64Decode

noncomputable section
namespace Quic.StreamOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.StreamOut.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

inductive Encoding where
  | small (word : BitVec 16)
  | full (word : BitVec 32)
  deriving DecidableEq

def encoding (off : Nat) : Encoding :=
  if isRVC (halfword off) then .small (halfword off)
  else .full (halfword (off + 2) ++ halfword off)

def Accepted (s : RAMMachine) : Encoding → Prop
  | .small bits => ∃ op, (encdec_compressed_backwards bits).run s = .ok op s ∧ supported op = true
  | .full bits => ∃ op, (encdec_backwards bits).run s = .ok op s ∧ supported op = true

variable (s : RAMMachine)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)

private def dictionary : List Encoding :=
  [.small 0x7131, .small 0xe006, .small 0xe422, .small 0xe826,
   .small 0xec4a, .small 0xf04e, .small 0xf452, .small 0xf856,
   .small 0xfc5a, .small 0xe0de, .small 0xe4e2, .small 0xe8e6,
   .small 0xecea, .small 0xf0ee, .small 0x8caa, .small 0x8ab2,
   .small 0x8d3a, .full 0x01058c13, .full 0x0005b283, .full 0x005c8933,
   .small 0x6584, .small 0x94e6, .full 0x0205b983, .small 0x99b6,
   .small 0x8dce, .full 0x0185ba03, .small 0x9a4e, .full 0x419902b3,
   .small 0xf896, .full 0x3a0c8513, .small 0x188c, .small 0x18b0,
   .full 0xbc2f20ef, .small 0x7be6, .small 0x42a1, .small 0xfc96,
   .full 0x03093283, .full 0x2002f293, .full 0x0c028163, .full 0x413a0333,
   .small 0x43e5, .full 0x0a736c63, .small 0x4285, .small 0xf116,
   .small 0x8526, .full 0x028a8593, .small 0x8662, .small 0x1114,
   .small 0x1138, .full 0xb62ff0ef, .small 0x752a, .small 0xcd59,
   .small 0x4291, .full 0x00598023, .small 0x0985, .full 0x02093283,
   .small 0x1888, .small 0x18ac, .small 0x0110, .full 0xbc6f20ef,
   .small 0x658a, .small 0x0130, .full 0x00064683, .full 0x00d98023,
   .small 0x0605, .small 0x15fd, .small 0xf9ed, .full 0x04093283,
   .full 0xba2f20ef, .full 0x06893283, .full 0xb7ef20ef, .full 0xdff2f293,
   .full 0x02593823, .small 0x429d, .small 0xe916, .small 0xed5e,
   .small 0x0908, .small 0x85ca, .full 0x00850613, .small 0x86d6,
   .full 0x3da000ef, .full 0x028a8513, .full 0xb52ff0ef, .full 0x4002f293,
   .full 0x08028f63, .small 0x43c5, .full 0x08736a63, .full 0xa98ff0ef,
   .small 0xcd2d, .small 0x4295, .full 0xafcf20ef, .full 0xad8f20ef,
   .full 0xbff2f293, .full 0x334000ef, .full 0xaacff0ef, .small 0x8316,
   .small 0x6f85, .full 0x01f37333, .full 0x0a030563, .full 0x1002f313,
   .full 0x08031963, .full 0x08736c63, .full 0x9e6ff0ef, .small 0xcd3d,
   .small 0x42c5, .full 0xa4af20ef, .full 0x15093283, .full 0xa26f20ef,
   .full 0x28e000ef, .full 0xa06ff0ef, .small 0x7ffd, .small 0x1ffd,
   .full 0x01f2f2b3, .small 0x4f85, .small 0x0fae, .full 0x14029e63,
   .full 0x08093283, .full 0x0ff2f293, .full 0x04028063, .full 0x08893303,
   .full 0x09093383, .full 0x40638633, .small 0x851a, .small 0x4581,
   .small 0x4b01, .small 0xa0c9, .full 0x12050c63, .small 0x932a,
   .full 0x08693423, .full 0xfc7367e3, .full 0x08090513, .small 0x4591,
   .small 0xf882, .small 0xfcae, .full 0xcc1fb0ef, .small 0xbf6d,
   .full 0x0802f293, .full 0x02028363, .full 0x06893303, .full 0x06093383,
   .full 0x00736d63, .small 0x851e, .small 0x4585, .small 0x4601,
   .small 0x4b05, .small 0xa8a5, .full 0xf7f2f293, .full 0x07893e03,
   .full 0x406e0eb3, .full 0x006e7363, .small 0x4e81, .full 0x00cef363,
   .small 0x8676, .full 0x7ff48f93, .full 0x041fbe03, .full 0x049fbf03,
   .full 0x41ee0eb3, .full 0x01ee7363, .full 0x0102fe13, .full 0x000e0c63,
   .full 0x0202fe13, .full 0x000e1863, .full 0x00c30e33, .full 0x407e0e33,
   .full 0x001e3593, .small 0xe191, .small 0xce3d, .small 0x4b09,
   .small 0xf8aa, .small 0xe132, .small 0xe55e, .full 0x419482b3,
   .full 0x000c3283, .small 0xed16, .full 0x413a02b3, .full 0x0079f293,
   .small 0xf516, .small 0x8566, .small 0x1890, .full 0xff89f713,
   .small 0x191c, .full 0x194000ef, .small 0xe139, .small 0x75ea,
   .small 0xc1a9, .small 0x99ae, .small 0x754a, .full 0xf00b02e3,
   .full 0xf45b04e3, .small 0x75e6, .small 0x660a, .full 0x06693423,
   .full 0x049fb383, .small 0x93aa, .full 0x047fb4a3, .full 0x00c56963,
   .small 0xc599, .full 0x0202e293, .full 0x41b982b3, .full 0x005d3023,
   .small 0x4501, .small 0x6082, .small 0x6422, .small 0x64c2,
   .small 0x6962, .small 0x7982, .small 0x7a22, .small 0x7ac2,
   .small 0x7b62, .small 0x6b86, .small 0x6c26, .small 0x6cc6,
   .small 0x6d66, .small 0x7d86, .small 0x6129, .small 0x8082]

private def certified (s : RAMMachine)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    List {bits : Encoding // Accepted s bits} :=
  [⟨.small 0x7131, decode_7131 s zca⟩,
   ⟨.small 0xe006, decode_e006 s zca⟩,
   ⟨.small 0xe422, decode_e422 s zca⟩,
   ⟨.small 0xe826, decode_e826 s zca⟩,
   ⟨.small 0xec4a, decode_ec4a s zca⟩,
   ⟨.small 0xf04e, decode_f04e s zca⟩,
   ⟨.small 0xf452, decode_f452 s zca⟩,
   ⟨.small 0xf856, decode_f856 s zca⟩,
   ⟨.small 0xfc5a, decode_fc5a s zca⟩,
   ⟨.small 0xe0de, decode_e0de s zca⟩,
   ⟨.small 0xe4e2, decode_e4e2 s zca⟩,
   ⟨.small 0xe8e6, decode_e8e6 s zca⟩,
   ⟨.small 0xecea, decode_ecea s zca⟩,
   ⟨.small 0xf0ee, decode_f0ee s zca⟩,
   ⟨.small 0x8caa, decode_8caa s zca⟩,
   ⟨.small 0x8ab2, decode_8ab2 s zca⟩,
   ⟨.small 0x8d3a, decode_8d3a s zca⟩,
   ⟨.full 0x01058c13, decode_01058c13 s cfi⟩,
   ⟨.full 0x0005b283, decode_0005b283 s cfi⟩,
   ⟨.full 0x005c8933, decode_005c8933 s cfi⟩,
   ⟨.small 0x6584, decode_6584 s zca⟩,
   ⟨.small 0x94e6, decode_94e6 s zca⟩,
   ⟨.full 0x0205b983, decode_0205b983 s cfi⟩,
   ⟨.small 0x99b6, decode_99b6 s zca⟩,
   ⟨.small 0x8dce, decode_8dce s zca⟩,
   ⟨.full 0x0185ba03, decode_0185ba03 s cfi⟩,
   ⟨.small 0x9a4e, decode_9a4e s zca⟩,
   ⟨.full 0x419902b3, decode_419902b3 s cfi⟩,
   ⟨.small 0xf896, decode_f896 s zca⟩,
   ⟨.full 0x3a0c8513, decode_3a0c8513 s cfi⟩,
   ⟨.small 0x188c, decode_188c s zca⟩,
   ⟨.small 0x18b0, decode_18b0 s zca⟩,
   ⟨.full 0xbc2f20ef, decode_bc2f20ef s cfi⟩,
   ⟨.small 0x7be6, decode_7be6 s zca⟩,
   ⟨.small 0x42a1, decode_42a1 s zca⟩,
   ⟨.small 0xfc96, decode_fc96 s zca⟩,
   ⟨.full 0x03093283, decode_03093283 s cfi⟩,
   ⟨.full 0x2002f293, decode_2002f293 s cfi⟩,
   ⟨.full 0x0c028163, decode_0c028163 s cfi⟩,
   ⟨.full 0x413a0333, decode_413a0333 s cfi⟩,
   ⟨.small 0x43e5, decode_43e5 s zca⟩,
   ⟨.full 0x0a736c63, decode_0a736c63 s cfi⟩,
   ⟨.small 0x4285, decode_4285 s zca⟩,
   ⟨.small 0xf116, decode_f116 s zca⟩,
   ⟨.small 0x8526, decode_8526 s zca⟩,
   ⟨.full 0x028a8593, decode_028a8593 s cfi⟩,
   ⟨.small 0x8662, decode_8662 s zca⟩,
   ⟨.small 0x1114, decode_1114 s zca⟩,
   ⟨.small 0x1138, decode_1138 s zca⟩,
   ⟨.full 0xb62ff0ef, decode_b62ff0ef s cfi⟩,
   ⟨.small 0x752a, decode_752a s zca⟩,
   ⟨.small 0xcd59, decode_cd59 s zca⟩,
   ⟨.small 0x4291, decode_4291 s zca⟩,
   ⟨.full 0x00598023, decode_00598023 s cfi⟩,
   ⟨.small 0x0985, decode_0985 s zca⟩,
   ⟨.full 0x02093283, decode_02093283 s cfi⟩,
   ⟨.small 0x1888, decode_1888 s zca⟩,
   ⟨.small 0x18ac, decode_18ac s zca⟩,
   ⟨.small 0x0110, decode_0110 s zca⟩,
   ⟨.full 0xbc6f20ef, decode_bc6f20ef s cfi⟩,
   ⟨.small 0x658a, decode_658a s zca⟩,
   ⟨.small 0x0130, decode_0130 s zca⟩,
   ⟨.full 0x00064683, decode_00064683 s cfi⟩,
   ⟨.full 0x00d98023, decode_00d98023 s cfi⟩,
   ⟨.small 0x0605, decode_0605 s zca⟩,
   ⟨.small 0x15fd, decode_15fd s zca⟩,
   ⟨.small 0xf9ed, decode_f9ed s zca⟩,
   ⟨.full 0x04093283, decode_04093283 s cfi⟩,
   ⟨.full 0xba2f20ef, decode_ba2f20ef s cfi⟩,
   ⟨.full 0x06893283, decode_06893283 s cfi⟩,
   ⟨.full 0xb7ef20ef, decode_b7ef20ef s cfi⟩,
   ⟨.full 0xdff2f293, decode_dff2f293 s cfi⟩,
   ⟨.full 0x02593823, decode_02593823 s cfi⟩,
   ⟨.small 0x429d, decode_429d s zca⟩,
   ⟨.small 0xe916, decode_e916 s zca⟩,
   ⟨.small 0xed5e, decode_ed5e s zca⟩,
   ⟨.small 0x0908, decode_0908 s zca⟩,
   ⟨.small 0x85ca, decode_85ca s zca⟩,
   ⟨.full 0x00850613, decode_00850613 s cfi⟩,
   ⟨.small 0x86d6, decode_86d6 s zca⟩,
   ⟨.full 0x3da000ef, decode_3da000ef s cfi⟩,
   ⟨.full 0x028a8513, decode_028a8513 s cfi⟩,
   ⟨.full 0xb52ff0ef, decode_b52ff0ef s cfi⟩,
   ⟨.full 0x4002f293, decode_4002f293 s cfi⟩,
   ⟨.full 0x08028f63, decode_08028f63 s cfi⟩,
   ⟨.small 0x43c5, decode_43c5 s zca⟩,
   ⟨.full 0x08736a63, decode_08736a63 s cfi⟩,
   ⟨.full 0xa98ff0ef, decode_a98ff0ef s cfi⟩,
   ⟨.small 0xcd2d, decode_cd2d s zca⟩,
   ⟨.small 0x4295, decode_4295 s zca⟩,
   ⟨.full 0xafcf20ef, decode_afcf20ef s cfi⟩,
   ⟨.full 0xad8f20ef, decode_ad8f20ef s cfi⟩,
   ⟨.full 0xbff2f293, decode_bff2f293 s cfi⟩,
   ⟨.full 0x334000ef, decode_334000ef s cfi⟩,
   ⟨.full 0xaacff0ef, decode_aacff0ef s cfi⟩,
   ⟨.small 0x8316, decode_8316 s zca⟩,
   ⟨.small 0x6f85, decode_6f85 s zca⟩,
   ⟨.full 0x01f37333, decode_01f37333 s cfi⟩,
   ⟨.full 0x0a030563, decode_0a030563 s cfi⟩,
   ⟨.full 0x1002f313, decode_1002f313 s cfi⟩,
   ⟨.full 0x08031963, decode_08031963 s cfi⟩,
   ⟨.full 0x08736c63, decode_08736c63 s cfi⟩,
   ⟨.full 0x9e6ff0ef, decode_9e6ff0ef s cfi⟩,
   ⟨.small 0xcd3d, decode_cd3d s zca⟩,
   ⟨.small 0x42c5, decode_42c5 s zca⟩,
   ⟨.full 0xa4af20ef, decode_a4af20ef s cfi⟩,
   ⟨.full 0x15093283, decode_15093283 s cfi⟩,
   ⟨.full 0xa26f20ef, decode_a26f20ef s cfi⟩,
   ⟨.full 0x28e000ef, decode_28e000ef s cfi⟩,
   ⟨.full 0xa06ff0ef, decode_a06ff0ef s cfi⟩,
   ⟨.small 0x7ffd, decode_7ffd s zca⟩,
   ⟨.small 0x1ffd, decode_1ffd s zca⟩,
   ⟨.full 0x01f2f2b3, decode_01f2f2b3 s cfi⟩,
   ⟨.small 0x4f85, decode_4f85 s zca⟩,
   ⟨.small 0x0fae, decode_0fae s zca⟩,
   ⟨.full 0x14029e63, decode_14029e63 s cfi⟩,
   ⟨.full 0x08093283, decode_08093283 s cfi⟩,
   ⟨.full 0x0ff2f293, decode_0ff2f293 s cfi⟩,
   ⟨.full 0x04028063, decode_04028063 s cfi⟩,
   ⟨.full 0x08893303, decode_08893303 s cfi⟩,
   ⟨.full 0x09093383, decode_09093383 s cfi⟩,
   ⟨.full 0x40638633, decode_40638633 s cfi⟩,
   ⟨.small 0x851a, decode_851a s zca⟩,
   ⟨.small 0x4581, decode_4581 s zca⟩,
   ⟨.small 0x4b01, decode_4b01 s zca⟩,
   ⟨.small 0xa0c9, decode_a0c9 s zca⟩,
   ⟨.full 0x12050c63, decode_12050c63 s cfi⟩,
   ⟨.small 0x932a, decode_932a s zca⟩,
   ⟨.full 0x08693423, decode_08693423 s cfi⟩,
   ⟨.full 0xfc7367e3, decode_fc7367e3 s cfi⟩,
   ⟨.full 0x08090513, decode_08090513 s cfi⟩,
   ⟨.small 0x4591, decode_4591 s zca⟩,
   ⟨.small 0xf882, decode_f882 s zca⟩,
   ⟨.small 0xfcae, decode_fcae s zca⟩,
   ⟨.full 0xcc1fb0ef, decode_cc1fb0ef s cfi⟩,
   ⟨.small 0xbf6d, decode_bf6d s zca⟩,
   ⟨.full 0x0802f293, decode_0802f293 s cfi⟩,
   ⟨.full 0x02028363, decode_02028363 s cfi⟩,
   ⟨.full 0x06893303, decode_06893303 s cfi⟩,
   ⟨.full 0x06093383, decode_06093383 s cfi⟩,
   ⟨.full 0x00736d63, decode_00736d63 s cfi⟩,
   ⟨.small 0x851e, decode_851e s zca⟩,
   ⟨.small 0x4585, decode_4585 s zca⟩,
   ⟨.small 0x4601, decode_4601 s zca⟩,
   ⟨.small 0x4b05, decode_4b05 s zca⟩,
   ⟨.small 0xa8a5, decode_a8a5 s zca⟩,
   ⟨.full 0xf7f2f293, decode_f7f2f293 s cfi⟩,
   ⟨.full 0x07893e03, decode_07893e03 s cfi⟩,
   ⟨.full 0x406e0eb3, decode_406e0eb3 s cfi⟩,
   ⟨.full 0x006e7363, decode_006e7363 s cfi⟩,
   ⟨.small 0x4e81, decode_4e81 s zca⟩,
   ⟨.full 0x00cef363, decode_00cef363 s cfi⟩,
   ⟨.small 0x8676, decode_8676 s zca⟩,
   ⟨.full 0x7ff48f93, decode_7ff48f93 s cfi⟩,
   ⟨.full 0x041fbe03, decode_041fbe03 s cfi⟩,
   ⟨.full 0x049fbf03, decode_049fbf03 s cfi⟩,
   ⟨.full 0x41ee0eb3, decode_41ee0eb3 s cfi⟩,
   ⟨.full 0x01ee7363, decode_01ee7363 s cfi⟩,
   ⟨.full 0x0102fe13, decode_0102fe13 s cfi⟩,
   ⟨.full 0x000e0c63, decode_000e0c63 s cfi⟩,
   ⟨.full 0x0202fe13, decode_0202fe13 s cfi⟩,
   ⟨.full 0x000e1863, decode_000e1863 s cfi⟩,
   ⟨.full 0x00c30e33, decode_00c30e33 s cfi⟩,
   ⟨.full 0x407e0e33, decode_407e0e33 s cfi⟩,
   ⟨.full 0x001e3593, decode_001e3593 s cfi⟩,
   ⟨.small 0xe191, decode_e191 s zca⟩,
   ⟨.small 0xce3d, decode_ce3d s zca⟩,
   ⟨.small 0x4b09, decode_4b09 s zca⟩,
   ⟨.small 0xf8aa, decode_f8aa s zca⟩,
   ⟨.small 0xe132, decode_e132 s zca⟩,
   ⟨.small 0xe55e, decode_e55e s zca⟩,
   ⟨.full 0x419482b3, decode_419482b3 s cfi⟩,
   ⟨.full 0x000c3283, decode_000c3283 s cfi⟩,
   ⟨.small 0xed16, decode_ed16 s zca⟩,
   ⟨.full 0x413a02b3, decode_413a02b3 s cfi⟩,
   ⟨.full 0x0079f293, decode_0079f293 s cfi⟩,
   ⟨.small 0xf516, decode_f516 s zca⟩,
   ⟨.small 0x8566, decode_8566 s zca⟩,
   ⟨.small 0x1890, decode_1890 s zca⟩,
   ⟨.full 0xff89f713, decode_ff89f713 s cfi⟩,
   ⟨.small 0x191c, decode_191c s zca⟩,
   ⟨.full 0x194000ef, decode_194000ef s cfi⟩,
   ⟨.small 0xe139, decode_e139 s zca⟩,
   ⟨.small 0x75ea, decode_75ea s zca⟩,
   ⟨.small 0xc1a9, decode_c1a9 s zca⟩,
   ⟨.small 0x99ae, decode_99ae s zca⟩,
   ⟨.small 0x754a, decode_754a s zca⟩,
   ⟨.full 0xf00b02e3, decode_f00b02e3 s cfi⟩,
   ⟨.full 0xf45b04e3, decode_f45b04e3 s cfi⟩,
   ⟨.small 0x75e6, decode_75e6 s zca⟩,
   ⟨.small 0x660a, decode_660a s zca⟩,
   ⟨.full 0x06693423, decode_06693423 s cfi⟩,
   ⟨.full 0x049fb383, decode_049fb383 s cfi⟩,
   ⟨.small 0x93aa, decode_93aa s zca⟩,
   ⟨.full 0x047fb4a3, decode_047fb4a3 s cfi⟩,
   ⟨.full 0x00c56963, decode_00c56963 s cfi⟩,
   ⟨.small 0xc599, decode_c599 s zca⟩,
   ⟨.full 0x0202e293, decode_0202e293 s cfi⟩,
   ⟨.full 0x41b982b3, decode_41b982b3 s cfi⟩,
   ⟨.full 0x005d3023, decode_005d3023 s cfi⟩,
   ⟨.small 0x4501, decode_4501 s zca⟩,
   ⟨.small 0x6082, decode_6082 s zca⟩,
   ⟨.small 0x6422, decode_6422 s zca⟩,
   ⟨.small 0x64c2, decode_64c2 s zca⟩,
   ⟨.small 0x6962, decode_6962 s zca⟩,
   ⟨.small 0x7982, decode_7982 s zca⟩,
   ⟨.small 0x7a22, decode_7a22 s zca⟩,
   ⟨.small 0x7ac2, decode_7ac2 s zca⟩,
   ⟨.small 0x7b62, decode_7b62 s zca⟩,
   ⟨.small 0x6b86, decode_6b86 s zca⟩,
   ⟨.small 0x6c26, decode_6c26 s zca⟩,
   ⟨.small 0x6cc6, decode_6cc6 s zca⟩,
   ⟨.small 0x6d66, decode_6d66 s zca⟩,
   ⟨.small 0x7d86, decode_7d86 s zca⟩,
   ⟨.small 0x6129, decode_6129 s zca⟩,
   ⟨.small 0x8082, decode_8082 s zca⟩]

private def valid (off : Nat) : Bool :=
  decide (encoding off ∈ dictionary ∧ off % 2 = 0 ∧
    off + 4 ≤ (fetchImage .linuxRV).length)

private theorem joinChecks {α : Type} {xs : List α} {test : α → Bool} {i n : Nat}
    (first : ((xs.drop i).take n).all test = true)
    (rest : (xs.drop (i+n)).all test = true) :
    (xs.drop i).all test = true := by
  have split := List.take_append_drop n (xs.drop i)
  have both := congrArg (fun ys => ys.all test) split
  simp only [List.all_append,List.drop_drop,first,rest,Bool.and_self] at both
  exact both.symm

private theorem block0 : ((rvSites.drop 0).take 42).all valid = true := by
  decide +kernel

private theorem block1 : ((rvSites.drop 42).take 42).all valid = true := by
  decide +kernel

private theorem block2 : ((rvSites.drop 84).take 42).all valid = true := by
  decide +kernel

private theorem block3 : ((rvSites.drop 126).take 42).all valid = true := by
  decide +kernel

private theorem block4 : ((rvSites.drop 168).take 42).all valid = true := by
  decide +kernel

private theorem block5 : ((rvSites.drop 210).take 42).all valid = true := by
  decide +kernel

private theorem block6 : ((rvSites.drop 252).take 42).all valid = true := by
  decide +kernel

private theorem block7 : ((rvSites.drop 294).take 42).all valid = true := by
  decide +kernel

private theorem block8 : (rvSites.drop 336).all valid = true := by
  decide +kernel

theorem coverage :
    ∀ off ∈ rvSites, encoding off ∈ dictionary ∧ off % 2 = 0 ∧
      off + 4 ≤ (fetchImage .linuxRV).length := by
  have test : (rvSites.all fun off =>
      decide (encoding off ∈ dictionary ∧ off % 2 = 0 ∧
        off + 4 ≤ (fetchImage .linuxRV).length)) = true := by
    exact joinChecks block0 (joinChecks block1 (joinChecks block2 (joinChecks block3 (joinChecks block4 (joinChecks block5 (joinChecks block6 (joinChecks block7 (block8))))))))
  intro off h
  exact of_decide_eq_true (List.all_eq_true.mp test off h)

include zca cfi in
theorem decoded {off : Nat} (h : off ∈ rvSites) :
    Accepted s (encoding off) ∧ off % 2 = 0 ∧ off + 4 ≤ (fetchImage .linuxRV).length := by
  obtain ⟨mem,even,fit⟩ := coverage off h
  have table : (certified s zca cfi).map Subtype.val = dictionary := by rfl
  rw [← table] at mem
  obtain ⟨item,_,eq⟩ := List.mem_map.mp mem
  exact ⟨eq ▸ item.property, even, fit⟩

end Quic.StreamOut.RISCV64
