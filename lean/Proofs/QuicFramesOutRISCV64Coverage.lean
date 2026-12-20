import Proofs.QuicFramesOutRISCV64Decode

noncomputable section
namespace Quic.FramesOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FramesOut.Registered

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
  | .small bits => ∃ op, (encdec_compressed_backwards bits).run s = .ok op s ∧ (supported op = true ∨ op = .C_EBREAK ())
  | .full bits => ∃ op, (encdec_backwards bits).run s = .ok op s ∧ (supported op = true ∨ op = .C_EBREAK ())

variable (s : RAMMachine)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)

private def dictionary : List Encoding :=
  [.small 0x7151, .small 0xe006, .small 0xe422, .small 0xe826,
   .small 0xec4a, .small 0xf04e, .small 0xf452, .small 0xf856,
   .small 0xfc5a, .small 0xe0de, .small 0xe4e2, .small 0xe8e6,
   .small 0xecea, .small 0xf0ee, .small 0x8caa, .small 0x6184,
   .small 0x94e6, .full 0x0085bc03, .small 0x9c66, .small 0x8ab2,
   .full 0x02063903, .full 0x0105b983, .small 0x99b6, .full 0x4a068a13,
   .small 0x8b4e, .small 0x8bba, .full 0x0084b283, .small 0x430d,
   .full 0x08628663, .full 0x048c3283, .full 0x18028863, .full 0x028c3283,
   .full 0x000c3303, .full 0x01037313, .full 0x02031a63, .full 0x16028e63,
   .small 0x4309, .full 0x02691563, .full 0x030c3303, .full 0x0d0cb383,
   .full 0x0063ff63, .full 0x419482b3, .small 0xf896, .small 0xfc82,
   .small 0x8566, .small 0x188c, .small 0x18b0, .small 0x0114,
   .full 0x61c000ef, .small 0x650a, .full 0x14050863, .full 0xb60a0613,
   .full 0x40c982b3, .full 0x0d0cb303, .small 0xfc9a, .small 0xe14a,
   .small 0x8562, .small 0x0134, .full 0x36a000ef, .small 0x62aa,
   .full 0x12028763, .full 0xb60a0993, .small 0x9996, .full 0x020c3423,
   .small 0x52fd, .full 0x025c3823, .full 0x000c3283, .full 0xfef2f293,
   .full 0x005c3023, .small 0xa239, .full 0x0484b283, .full 0x2002f293,
   .full 0x2e028a63, .full 0x413a02b3, .small 0x4361, .full 0x2e62e563,
   .full 0x4002f293, .full 0x02028363, .full 0x00691463, .small 0x42f5,
   .small 0xa831, .small 0x42f1, .full 0x00598023, .small 0x42b1,
   .full 0x005980a3, .full 0x00098123, .full 0x000981a3, .small 0x0991,
   .small 0xa885, .full 0x00198513, .small 0x68ac, .small 0xe92e,
   .small 0x4621, .small 0xed32, .small 0xf92a, .small 0x0908,
   .small 0x092c, .small 0x1110, .full 0xe95f20ef, .small 0xc111,
   .small 0x9002, .small 0x754a, .small 0x112c, .small 0x760a,
   .full 0x00b566b3, .small 0x8a9d, .small 0xea91, .small 0x4721,
   .full 0x00e66863, .small 0x619c, .small 0xe11c, .small 0x0521,
   .small 0x05a1, .small 0x1661, .small 0xbfcd, .small 0xca09,
   .full 0x0005c783, .full 0x00f50023, .small 0x0505, .small 0x0585,
   .small 0x167d, .small 0xbfc5, .full 0x00050023, .full 0x00150993,
   .full 0x00029563, .full 0x00098023, .small 0x0985, .small 0x4289,
   .full 0x04590563, .small 0x4589, .small 0xe9ae, .small 0x0988,
   .small 0x09ac, .full 0x833fa0ef, .small 0x656e, .small 0x9526,
   .full 0x00053283, .full 0x0022f293, .full 0x22029663, .small 0x4285,
   .full 0x02590463, .small 0x4585, .full 0x811fa0ef, .full 0x0022f313,
   .full 0x00030663, .full 0x0042f313, .full 0x20030163, .full 0xdff2f293,
   .full 0x0454b423, .small 0xaacd, .full 0x180c3283, .full 0x178c3303,
   .full 0x1262fc63, .small 0xe196, .small 0x8526, .full 0x028a8593,
   .small 0x8662, .small 0x0194, .small 0x01b8, .full 0xd4bff0ef,
   .small 0x652e, .full 0x10050f63, .full 0x413a03b3, .small 0x4e2d,
   .full 0x107e7a63, .full 0x41c383b3, .full 0x40530e33, .full 0x01c3f363,
   .small 0x8e1e, .small 0x4e99, .full 0x01d98023, .small 0xe5f2,
   .small 0x854e, .small 0x8596, .full 0xd83f20ef, .small 0x65ae,
   .small 0xf8ae, .small 0xe12a, .small 0x1888, .small 0x18ac,
   .full 0xd9ff20ef, .full 0x07814603, .full 0x00c50023, .full 0x07914603,
   .full 0x00c500a3, .small 0x0509, .full 0x170c3583, .small 0x95e6,
   .small 0x628e, .small 0x6e2e, .small 0x9596, .small 0x8672,
   .small 0xf1b2, .small 0x962a, .small 0xf5b2, .full 0x00b56633,
   .small 0x8a1d, .small 0xe611, .small 0x1190, .full 0xdb8f20ef,
   .small 0x752e, .small 0xa805, .small 0x760e, .small 0x89aa,
   .full 0x01c28333, .full 0x186c3023, .small 0x4305, .full 0x030e1713,
   .full 0x00576733, .small 0xe19a, .small 0xe5ba, .small 0x8556,
   .small 0x018c, .full 0xcd3ff0ef, .full 0x028a8513, .full 0xcbbff0ef,
   .full 0x02591d63, .full 0x02629863, .small 0xfc96, .small 0xe116,
   .full 0x0079f293, .small 0xe516, .small 0x8656, .full 0xff89f693,
   .small 0x0918, .full 0x462000ef, .small 0x62ca, .full 0x028ab283,
   .full 0x06029063, .full 0x0082f293, .full 0x00029c63, .full 0x04691d63,
   .small 0x6f89, .full 0x01f2f2b3, .full 0x04028663, .full 0x0549f463,
   .small 0x4281, .full 0xbabff0ef, .small 0xc51d, .full 0xc27ff0ef,
   .small 0x7ff9, .small 0x1ffd, .full 0xff72f293, .full 0x416982b3,
   .full 0x005bb023, .small 0x4501, .small 0x6082, .small 0x6422,
   .small 0x64c2, .small 0x6962, .small 0x7982, .small 0x7a22,
   .small 0x7ac2, .small 0x7b62, .small 0x6b86, .small 0x6c26,
   .small 0x6cc6, .small 0x6d66, .small 0x7d86, .small 0x616d,
   .small 0x8082]

private theorem accept {α : Type} {f : α → Prop} {g : α → Prop} {v : α}
    (h : ∃ x, f x ∧ g x) : ∃ x, f x ∧ (g x ∨ x = v) := by
  obtain ⟨x,hx,hg⟩ := h
  exact ⟨x,hx,.inl hg⟩

private def certified (s : RAMMachine)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    List {bits : Encoding // Accepted s bits} :=
  [⟨.small 0x7151, accept (decode_7151 s zca)⟩,
   ⟨.small 0xe006, accept (decode_e006 s zca)⟩,
   ⟨.small 0xe422, accept (decode_e422 s zca)⟩,
   ⟨.small 0xe826, accept (decode_e826 s zca)⟩,
   ⟨.small 0xec4a, accept (decode_ec4a s zca)⟩,
   ⟨.small 0xf04e, accept (decode_f04e s zca)⟩,
   ⟨.small 0xf452, accept (decode_f452 s zca)⟩,
   ⟨.small 0xf856, accept (decode_f856 s zca)⟩,
   ⟨.small 0xfc5a, accept (decode_fc5a s zca)⟩,
   ⟨.small 0xe0de, accept (decode_e0de s zca)⟩,
   ⟨.small 0xe4e2, accept (decode_e4e2 s zca)⟩,
   ⟨.small 0xe8e6, accept (decode_e8e6 s zca)⟩,
   ⟨.small 0xecea, accept (decode_ecea s zca)⟩,
   ⟨.small 0xf0ee, accept (decode_f0ee s zca)⟩,
   ⟨.small 0x8caa, accept (decode_8caa s zca)⟩,
   ⟨.small 0x6184, accept (decode_6184 s zca)⟩,
   ⟨.small 0x94e6, accept (decode_94e6 s zca)⟩,
   ⟨.full 0x0085bc03, accept (decode_0085bc03 s cfi)⟩,
   ⟨.small 0x9c66, accept (decode_9c66 s zca)⟩,
   ⟨.small 0x8ab2, accept (decode_8ab2 s zca)⟩,
   ⟨.full 0x02063903, accept (decode_02063903 s cfi)⟩,
   ⟨.full 0x0105b983, accept (decode_0105b983 s cfi)⟩,
   ⟨.small 0x99b6, accept (decode_99b6 s zca)⟩,
   ⟨.full 0x4a068a13, accept (decode_4a068a13 s cfi)⟩,
   ⟨.small 0x8b4e, accept (decode_8b4e s zca)⟩,
   ⟨.small 0x8bba, accept (decode_8bba s zca)⟩,
   ⟨.full 0x0084b283, accept (decode_0084b283 s cfi)⟩,
   ⟨.small 0x430d, accept (decode_430d s zca)⟩,
   ⟨.full 0x08628663, accept (decode_08628663 s cfi)⟩,
   ⟨.full 0x048c3283, accept (decode_048c3283 s cfi)⟩,
   ⟨.full 0x18028863, accept (decode_18028863 s cfi)⟩,
   ⟨.full 0x028c3283, accept (decode_028c3283 s cfi)⟩,
   ⟨.full 0x000c3303, accept (decode_000c3303 s cfi)⟩,
   ⟨.full 0x01037313, accept (decode_01037313 s cfi)⟩,
   ⟨.full 0x02031a63, accept (decode_02031a63 s cfi)⟩,
   ⟨.full 0x16028e63, accept (decode_16028e63 s cfi)⟩,
   ⟨.small 0x4309, accept (decode_4309 s zca)⟩,
   ⟨.full 0x02691563, accept (decode_02691563 s cfi)⟩,
   ⟨.full 0x030c3303, accept (decode_030c3303 s cfi)⟩,
   ⟨.full 0x0d0cb383, accept (decode_0d0cb383 s cfi)⟩,
   ⟨.full 0x0063ff63, accept (decode_0063ff63 s cfi)⟩,
   ⟨.full 0x419482b3, accept (decode_419482b3 s cfi)⟩,
   ⟨.small 0xf896, accept (decode_f896 s zca)⟩,
   ⟨.small 0xfc82, accept (decode_fc82 s zca)⟩,
   ⟨.small 0x8566, accept (decode_8566 s zca)⟩,
   ⟨.small 0x188c, accept (decode_188c s zca)⟩,
   ⟨.small 0x18b0, accept (decode_18b0 s zca)⟩,
   ⟨.small 0x0114, accept (decode_0114 s zca)⟩,
   ⟨.full 0x61c000ef, accept (decode_61c000ef s cfi)⟩,
   ⟨.small 0x650a, accept (decode_650a s zca)⟩,
   ⟨.full 0x14050863, accept (decode_14050863 s cfi)⟩,
   ⟨.full 0xb60a0613, accept (decode_b60a0613 s cfi)⟩,
   ⟨.full 0x40c982b3, accept (decode_40c982b3 s cfi)⟩,
   ⟨.full 0x0d0cb303, accept (decode_0d0cb303 s cfi)⟩,
   ⟨.small 0xfc9a, accept (decode_fc9a s zca)⟩,
   ⟨.small 0xe14a, accept (decode_e14a s zca)⟩,
   ⟨.small 0x8562, accept (decode_8562 s zca)⟩,
   ⟨.small 0x0134, accept (decode_0134 s zca)⟩,
   ⟨.full 0x36a000ef, accept (decode_36a000ef s cfi)⟩,
   ⟨.small 0x62aa, accept (decode_62aa s zca)⟩,
   ⟨.full 0x12028763, accept (decode_12028763 s cfi)⟩,
   ⟨.full 0xb60a0993, accept (decode_b60a0993 s cfi)⟩,
   ⟨.small 0x9996, accept (decode_9996 s zca)⟩,
   ⟨.full 0x020c3423, accept (decode_020c3423 s cfi)⟩,
   ⟨.small 0x52fd, accept (decode_52fd s zca)⟩,
   ⟨.full 0x025c3823, accept (decode_025c3823 s cfi)⟩,
   ⟨.full 0x000c3283, accept (decode_000c3283 s cfi)⟩,
   ⟨.full 0xfef2f293, accept (decode_fef2f293 s cfi)⟩,
   ⟨.full 0x005c3023, accept (decode_005c3023 s cfi)⟩,
   ⟨.small 0xa239, accept (decode_a239 s zca)⟩,
   ⟨.full 0x0484b283, accept (decode_0484b283 s cfi)⟩,
   ⟨.full 0x2002f293, accept (decode_2002f293 s cfi)⟩,
   ⟨.full 0x2e028a63, accept (decode_2e028a63 s cfi)⟩,
   ⟨.full 0x413a02b3, accept (decode_413a02b3 s cfi)⟩,
   ⟨.small 0x4361, accept (decode_4361 s zca)⟩,
   ⟨.full 0x2e62e563, accept (decode_2e62e563 s cfi)⟩,
   ⟨.full 0x4002f293, accept (decode_4002f293 s cfi)⟩,
   ⟨.full 0x02028363, accept (decode_02028363 s cfi)⟩,
   ⟨.full 0x00691463, accept (decode_00691463 s cfi)⟩,
   ⟨.small 0x42f5, accept (decode_42f5 s zca)⟩,
   ⟨.small 0xa831, accept (decode_a831 s zca)⟩,
   ⟨.small 0x42f1, accept (decode_42f1 s zca)⟩,
   ⟨.full 0x00598023, accept (decode_00598023 s cfi)⟩,
   ⟨.small 0x42b1, accept (decode_42b1 s zca)⟩,
   ⟨.full 0x005980a3, accept (decode_005980a3 s cfi)⟩,
   ⟨.full 0x00098123, accept (decode_00098123 s cfi)⟩,
   ⟨.full 0x000981a3, accept (decode_000981a3 s cfi)⟩,
   ⟨.small 0x0991, accept (decode_0991 s zca)⟩,
   ⟨.small 0xa885, accept (decode_a885 s zca)⟩,
   ⟨.full 0x00198513, accept (decode_00198513 s cfi)⟩,
   ⟨.small 0x68ac, accept (decode_68ac s zca)⟩,
   ⟨.small 0xe92e, accept (decode_e92e s zca)⟩,
   ⟨.small 0x4621, accept (decode_4621 s zca)⟩,
   ⟨.small 0xed32, accept (decode_ed32 s zca)⟩,
   ⟨.small 0xf92a, accept (decode_f92a s zca)⟩,
   ⟨.small 0x0908, accept (decode_0908 s zca)⟩,
   ⟨.small 0x092c, accept (decode_092c s zca)⟩,
   ⟨.small 0x1110, accept (decode_1110 s zca)⟩,
   ⟨.full 0xe95f20ef, accept (decode_e95f20ef s cfi)⟩,
   ⟨.small 0xc111, accept (decode_c111 s zca)⟩,
   ⟨.small 0x9002, ⟨_,decode_9002 s zca,.inr rfl⟩⟩,
   ⟨.small 0x754a, accept (decode_754a s zca)⟩,
   ⟨.small 0x112c, accept (decode_112c s zca)⟩,
   ⟨.small 0x760a, accept (decode_760a s zca)⟩,
   ⟨.full 0x00b566b3, accept (decode_00b566b3 s cfi)⟩,
   ⟨.small 0x8a9d, accept (decode_8a9d s zca)⟩,
   ⟨.small 0xea91, accept (decode_ea91 s zca)⟩,
   ⟨.small 0x4721, accept (decode_4721 s zca)⟩,
   ⟨.full 0x00e66863, accept (decode_00e66863 s cfi)⟩,
   ⟨.small 0x619c, accept (decode_619c s zca)⟩,
   ⟨.small 0xe11c, accept (decode_e11c s zca)⟩,
   ⟨.small 0x0521, accept (decode_0521 s zca)⟩,
   ⟨.small 0x05a1, accept (decode_05a1 s zca)⟩,
   ⟨.small 0x1661, accept (decode_1661 s zca)⟩,
   ⟨.small 0xbfcd, accept (decode_bfcd s zca)⟩,
   ⟨.small 0xca09, accept (decode_ca09 s zca)⟩,
   ⟨.full 0x0005c783, accept (decode_0005c783 s cfi)⟩,
   ⟨.full 0x00f50023, accept (decode_00f50023 s cfi)⟩,
   ⟨.small 0x0505, accept (decode_0505 s zca)⟩,
   ⟨.small 0x0585, accept (decode_0585 s zca)⟩,
   ⟨.small 0x167d, accept (decode_167d s zca)⟩,
   ⟨.small 0xbfc5, accept (decode_bfc5 s zca)⟩,
   ⟨.full 0x00050023, accept (decode_00050023 s cfi)⟩,
   ⟨.full 0x00150993, accept (decode_00150993 s cfi)⟩,
   ⟨.full 0x00029563, accept (decode_00029563 s cfi)⟩,
   ⟨.full 0x00098023, accept (decode_00098023 s cfi)⟩,
   ⟨.small 0x0985, accept (decode_0985 s zca)⟩,
   ⟨.small 0x4289, accept (decode_4289 s zca)⟩,
   ⟨.full 0x04590563, accept (decode_04590563 s cfi)⟩,
   ⟨.small 0x4589, accept (decode_4589 s zca)⟩,
   ⟨.small 0xe9ae, accept (decode_e9ae s zca)⟩,
   ⟨.small 0x0988, accept (decode_0988 s zca)⟩,
   ⟨.small 0x09ac, accept (decode_09ac s zca)⟩,
   ⟨.full 0x833fa0ef, accept (decode_833fa0ef s cfi)⟩,
   ⟨.small 0x656e, accept (decode_656e s zca)⟩,
   ⟨.small 0x9526, accept (decode_9526 s zca)⟩,
   ⟨.full 0x00053283, accept (decode_00053283 s cfi)⟩,
   ⟨.full 0x0022f293, accept (decode_0022f293 s cfi)⟩,
   ⟨.full 0x22029663, accept (decode_22029663 s cfi)⟩,
   ⟨.small 0x4285, accept (decode_4285 s zca)⟩,
   ⟨.full 0x02590463, accept (decode_02590463 s cfi)⟩,
   ⟨.small 0x4585, accept (decode_4585 s zca)⟩,
   ⟨.full 0x811fa0ef, accept (decode_811fa0ef s cfi)⟩,
   ⟨.full 0x0022f313, accept (decode_0022f313 s cfi)⟩,
   ⟨.full 0x00030663, accept (decode_00030663 s cfi)⟩,
   ⟨.full 0x0042f313, accept (decode_0042f313 s cfi)⟩,
   ⟨.full 0x20030163, accept (decode_20030163 s cfi)⟩,
   ⟨.full 0xdff2f293, accept (decode_dff2f293 s cfi)⟩,
   ⟨.full 0x0454b423, accept (decode_0454b423 s cfi)⟩,
   ⟨.small 0xaacd, accept (decode_aacd s zca)⟩,
   ⟨.full 0x180c3283, accept (decode_180c3283 s cfi)⟩,
   ⟨.full 0x178c3303, accept (decode_178c3303 s cfi)⟩,
   ⟨.full 0x1262fc63, accept (decode_1262fc63 s cfi)⟩,
   ⟨.small 0xe196, accept (decode_e196 s zca)⟩,
   ⟨.small 0x8526, accept (decode_8526 s zca)⟩,
   ⟨.full 0x028a8593, accept (decode_028a8593 s cfi)⟩,
   ⟨.small 0x8662, accept (decode_8662 s zca)⟩,
   ⟨.small 0x0194, accept (decode_0194 s zca)⟩,
   ⟨.small 0x01b8, accept (decode_01b8 s zca)⟩,
   ⟨.full 0xd4bff0ef, accept (decode_d4bff0ef s cfi)⟩,
   ⟨.small 0x652e, accept (decode_652e s zca)⟩,
   ⟨.full 0x10050f63, accept (decode_10050f63 s cfi)⟩,
   ⟨.full 0x413a03b3, accept (decode_413a03b3 s cfi)⟩,
   ⟨.small 0x4e2d, accept (decode_4e2d s zca)⟩,
   ⟨.full 0x107e7a63, accept (decode_107e7a63 s cfi)⟩,
   ⟨.full 0x41c383b3, accept (decode_41c383b3 s cfi)⟩,
   ⟨.full 0x40530e33, accept (decode_40530e33 s cfi)⟩,
   ⟨.full 0x01c3f363, accept (decode_01c3f363 s cfi)⟩,
   ⟨.small 0x8e1e, accept (decode_8e1e s zca)⟩,
   ⟨.small 0x4e99, accept (decode_4e99 s zca)⟩,
   ⟨.full 0x01d98023, accept (decode_01d98023 s cfi)⟩,
   ⟨.small 0xe5f2, accept (decode_e5f2 s zca)⟩,
   ⟨.small 0x854e, accept (decode_854e s zca)⟩,
   ⟨.small 0x8596, accept (decode_8596 s zca)⟩,
   ⟨.full 0xd83f20ef, accept (decode_d83f20ef s cfi)⟩,
   ⟨.small 0x65ae, accept (decode_65ae s zca)⟩,
   ⟨.small 0xf8ae, accept (decode_f8ae s zca)⟩,
   ⟨.small 0xe12a, accept (decode_e12a s zca)⟩,
   ⟨.small 0x1888, accept (decode_1888 s zca)⟩,
   ⟨.small 0x18ac, accept (decode_18ac s zca)⟩,
   ⟨.full 0xd9ff20ef, accept (decode_d9ff20ef s cfi)⟩,
   ⟨.full 0x07814603, accept (decode_07814603 s cfi)⟩,
   ⟨.full 0x00c50023, accept (decode_00c50023 s cfi)⟩,
   ⟨.full 0x07914603, accept (decode_07914603 s cfi)⟩,
   ⟨.full 0x00c500a3, accept (decode_00c500a3 s cfi)⟩,
   ⟨.small 0x0509, accept (decode_0509 s zca)⟩,
   ⟨.full 0x170c3583, accept (decode_170c3583 s cfi)⟩,
   ⟨.small 0x95e6, accept (decode_95e6 s zca)⟩,
   ⟨.small 0x628e, accept (decode_628e s zca)⟩,
   ⟨.small 0x6e2e, accept (decode_6e2e s zca)⟩,
   ⟨.small 0x9596, accept (decode_9596 s zca)⟩,
   ⟨.small 0x8672, accept (decode_8672 s zca)⟩,
   ⟨.small 0xf1b2, accept (decode_f1b2 s zca)⟩,
   ⟨.small 0x962a, accept (decode_962a s zca)⟩,
   ⟨.small 0xf5b2, accept (decode_f5b2 s zca)⟩,
   ⟨.full 0x00b56633, accept (decode_00b56633 s cfi)⟩,
   ⟨.small 0x8a1d, accept (decode_8a1d s zca)⟩,
   ⟨.small 0xe611, accept (decode_e611 s zca)⟩,
   ⟨.small 0x1190, accept (decode_1190 s zca)⟩,
   ⟨.full 0xdb8f20ef, accept (decode_db8f20ef s cfi)⟩,
   ⟨.small 0x752e, accept (decode_752e s zca)⟩,
   ⟨.small 0xa805, accept (decode_a805 s zca)⟩,
   ⟨.small 0x760e, accept (decode_760e s zca)⟩,
   ⟨.small 0x89aa, accept (decode_89aa s zca)⟩,
   ⟨.full 0x01c28333, accept (decode_01c28333 s cfi)⟩,
   ⟨.full 0x186c3023, accept (decode_186c3023 s cfi)⟩,
   ⟨.small 0x4305, accept (decode_4305 s zca)⟩,
   ⟨.full 0x030e1713, accept (decode_030e1713 s cfi)⟩,
   ⟨.full 0x00576733, accept (decode_00576733 s cfi)⟩,
   ⟨.small 0xe19a, accept (decode_e19a s zca)⟩,
   ⟨.small 0xe5ba, accept (decode_e5ba s zca)⟩,
   ⟨.small 0x8556, accept (decode_8556 s zca)⟩,
   ⟨.small 0x018c, accept (decode_018c s zca)⟩,
   ⟨.full 0xcd3ff0ef, accept (decode_cd3ff0ef s cfi)⟩,
   ⟨.full 0x028a8513, accept (decode_028a8513 s cfi)⟩,
   ⟨.full 0xcbbff0ef, accept (decode_cbbff0ef s cfi)⟩,
   ⟨.full 0x02591d63, accept (decode_02591d63 s cfi)⟩,
   ⟨.full 0x02629863, accept (decode_02629863 s cfi)⟩,
   ⟨.small 0xfc96, accept (decode_fc96 s zca)⟩,
   ⟨.small 0xe116, accept (decode_e116 s zca)⟩,
   ⟨.full 0x0079f293, accept (decode_0079f293 s cfi)⟩,
   ⟨.small 0xe516, accept (decode_e516 s zca)⟩,
   ⟨.small 0x8656, accept (decode_8656 s zca)⟩,
   ⟨.full 0xff89f693, accept (decode_ff89f693 s cfi)⟩,
   ⟨.small 0x0918, accept (decode_0918 s zca)⟩,
   ⟨.full 0x462000ef, accept (decode_462000ef s cfi)⟩,
   ⟨.small 0x62ca, accept (decode_62ca s zca)⟩,
   ⟨.full 0x028ab283, accept (decode_028ab283 s cfi)⟩,
   ⟨.full 0x06029063, accept (decode_06029063 s cfi)⟩,
   ⟨.full 0x0082f293, accept (decode_0082f293 s cfi)⟩,
   ⟨.full 0x00029c63, accept (decode_00029c63 s cfi)⟩,
   ⟨.full 0x04691d63, accept (decode_04691d63 s cfi)⟩,
   ⟨.small 0x6f89, accept (decode_6f89 s zca)⟩,
   ⟨.full 0x01f2f2b3, accept (decode_01f2f2b3 s cfi)⟩,
   ⟨.full 0x04028663, accept (decode_04028663 s cfi)⟩,
   ⟨.full 0x0549f463, accept (decode_0549f463 s cfi)⟩,
   ⟨.small 0x4281, accept (decode_4281 s zca)⟩,
   ⟨.full 0xbabff0ef, accept (decode_babff0ef s cfi)⟩,
   ⟨.small 0xc51d, accept (decode_c51d s zca)⟩,
   ⟨.full 0xc27ff0ef, accept (decode_c27ff0ef s cfi)⟩,
   ⟨.small 0x7ff9, accept (decode_7ff9 s zca)⟩,
   ⟨.small 0x1ffd, accept (decode_1ffd s zca)⟩,
   ⟨.full 0xff72f293, accept (decode_ff72f293 s cfi)⟩,
   ⟨.full 0x416982b3, accept (decode_416982b3 s cfi)⟩,
   ⟨.full 0x005bb023, accept (decode_005bb023 s cfi)⟩,
   ⟨.small 0x4501, accept (decode_4501 s zca)⟩,
   ⟨.small 0x6082, accept (decode_6082 s zca)⟩,
   ⟨.small 0x6422, accept (decode_6422 s zca)⟩,
   ⟨.small 0x64c2, accept (decode_64c2 s zca)⟩,
   ⟨.small 0x6962, accept (decode_6962 s zca)⟩,
   ⟨.small 0x7982, accept (decode_7982 s zca)⟩,
   ⟨.small 0x7a22, accept (decode_7a22 s zca)⟩,
   ⟨.small 0x7ac2, accept (decode_7ac2 s zca)⟩,
   ⟨.small 0x7b62, accept (decode_7b62 s zca)⟩,
   ⟨.small 0x6b86, accept (decode_6b86 s zca)⟩,
   ⟨.small 0x6c26, accept (decode_6c26 s zca)⟩,
   ⟨.small 0x6cc6, accept (decode_6cc6 s zca)⟩,
   ⟨.small 0x6d66, accept (decode_6d66 s zca)⟩,
   ⟨.small 0x7d86, accept (decode_7d86 s zca)⟩,
   ⟨.small 0x616d, accept (decode_616d s zca)⟩,
   ⟨.small 0x8082, accept (decode_8082 s zca)⟩]

private def check (off : Nat) := decide (encoding off ∈ dictionary ∧ off % 2 = 0 ∧
  off + 4 ≤ (fetchImage .linuxRV).length)

private theorem joinChecks {α : Type} {xs : List α} {test : α → Bool} {i n : Nat}
    (first : ((xs.drop i).take n).all test = true)
    (rest : (xs.drop (i+n)).all test = true) :
    (xs.drop i).all test = true := by
  have split := List.take_append_drop n (xs.drop i)
  have both := congrArg (fun ys => ys.all test) split
  simp only [List.all_append,List.drop_drop,first,rest,Bool.and_self] at both
  exact both.symm

private theorem proof0 : ((rvSites.drop 0).take 46).all check = true := by
  decide +kernel

private theorem proof1 : ((rvSites.drop 46).take 46).all check = true := by
  decide +kernel

private theorem proof2 : ((rvSites.drop 92).take 46).all check = true := by
  decide +kernel

private theorem proof3 : ((rvSites.drop 138).take 46).all check = true := by
  decide +kernel

private theorem proof4 : ((rvSites.drop 184).take 46).all check = true := by
  decide +kernel

private theorem proof5 : ((rvSites.drop 230).take 46).all check = true := by
  decide +kernel

private theorem proof6 : ((rvSites.drop 276).take 46).all check = true := by
  decide +kernel

private theorem proof7 : (rvSites.drop 322).all check = true := by
  decide +kernel

theorem coverage :
    ∀ off ∈ rvSites, encoding off ∈ dictionary ∧ off % 2 = 0 ∧
      off + 4 ≤ (fetchImage .linuxRV).length := by
  have test : rvSites.all check = true := joinChecks proof0 (joinChecks proof1 (joinChecks proof2 (joinChecks proof3 (joinChecks proof4 (joinChecks proof5 (joinChecks proof6 (proof7)))))))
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

end Quic.FramesOut.RISCV64
