import Proofs.QuicPacketBuildRISCV64Decode

noncomputable section
namespace Quic.PacketBuild.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PacketBuild.Registered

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
  [.small 0x7131, .small 0xe006, .small 0xe422, .small 0xe826,
   .small 0xec4a, .small 0xf04e, .small 0xf452, .small 0xf856,
   .small 0xfc5a, .small 0xe0de, .small 0xe4e2, .small 0xe8e6,
   .small 0xecea, .small 0xf0ee, .small 0x8caa, .small 0x6184,
   .small 0x94e6, .full 0x0085b903, .full 0x0105b983, .small 0x8a32,
   .small 0x8ab6, .small 0xf14a, .small 0x1108, .small 0x112c,
   .full 0xd0dfa0ef, .small 0x752a, .small 0x9526, .small 0x8c2a,
   .small 0x8556, .full 0x0a000593, .small 0xf92e, .small 0x190c,
   .full 0xbe9f20ef, .full 0x013ab023, .small 0x99d2, .full 0x032ab023,
   .full 0x008c3283, .full 0x005abc23, .small 0x4289, .full 0x0e590e63,
   .full 0x00591293, .full 0x0c32e293, .full 0x00598023, .full 0x000980a3,
   .full 0x00098123, .full 0x000981a3, .small 0x4285, .full 0x00598223,
   .small 0x74b0, .full 0x00c982a3, .full 0x00698513, .full 0x07048593,
   .small 0xca09, .full 0x0005c683, .full 0x00d50023, .small 0x0585,
   .small 0x0505, .small 0x167d, .small 0xfa6d, .small 0x42a1,
   .full 0x00550023, .full 0x06048593, .small 0x4621, .small 0x8b2a,
   .full 0x08091663, .full 0x0104b283, .full 0x1504b583, .full 0x00028363,
   .small 0x4581, .small 0x855a, .full 0x498a0313, .full 0x41630333,
   .full 0x10b36363, .small 0x8bae, .small 0xf8ae, .small 0xfcb2,
   .small 0xe92a, .small 0x1888, .small 0x18ac, .small 0x0110,
   .full 0xa4cf30ef, .small 0xc111, .small 0x9002, .small 0x654a,
   .small 0x012c, .small 0x660a, .full 0x00b566b3, .small 0x8a9d,
   .small 0xea91, .small 0x4721, .full 0x00e66863, .small 0x619c,
   .small 0xe11c, .small 0x0521, .small 0x05a1, .small 0x1661,
   .small 0xbfcd, .full 0x0005c783, .full 0x00f50023, .small 0xbfc5,
   .full 0x020b8063, .full 0x1484b583, .small 0x95e6, .small 0x865e,
   .full 0x414b02b3, .full 0x025abc23, .small 0x0b09, .small 0xa03d,
   .full 0x7c84b283, .small 0x028a, .full 0x0432e293, .full 0x00198513,
   .full 0x018ab283, .full 0x0182d313, .full 0x006b0023, .full 0x0102d313,
   .full 0x006b00a3, .full 0x0082d313, .full 0x006b0123, .full 0x005b01a3,
   .small 0x0b11, .full 0x413b02b3, .full 0x005ab423, .small 0x86d2,
   .full 0x419482b3, .small 0xf896, .full 0x419c02b3, .small 0xfc96,
   .full 0x40db02b3, .small 0xe116, .small 0x8566, .small 0x188c,
   .small 0x8656, .small 0x0138, .full 0x1b2000ef, .small 0x62aa,
   .full 0x00028963, .full 0x005ab823, .small 0x0285, .full 0x005c3423,
   .small 0x4501, .small 0x6082, .small 0x6422, .small 0x64c2,
   .small 0x6962, .small 0x7982, .small 0x7a22, .small 0x7ac2,
   .small 0x7b62, .small 0x6b86, .small 0x6c26, .small 0x6cc6,
   .small 0x6d66, .small 0x7d86, .small 0x6129, .small 0x8082]

private theorem accept {α : Type} {f : α → Prop} {g : α → Prop} {v : α}
    (h : ∃ x, f x ∧ g x) : ∃ x, f x ∧ (g x ∨ x = v) := by
  obtain ⟨x,hx,hg⟩ := h
  exact ⟨x,hx,.inl hg⟩

private def certified (s : RAMMachine)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    List {bits : Encoding // Accepted s bits} :=
  [⟨.small 0x7131, accept (decode_7131 s zca)⟩,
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
   ⟨.full 0x0085b903, accept (decode_0085b903 s cfi)⟩,
   ⟨.full 0x0105b983, accept (decode_0105b983 s cfi)⟩,
   ⟨.small 0x8a32, accept (decode_8a32 s zca)⟩,
   ⟨.small 0x8ab6, accept (decode_8ab6 s zca)⟩,
   ⟨.small 0xf14a, accept (decode_f14a s zca)⟩,
   ⟨.small 0x1108, accept (decode_1108 s zca)⟩,
   ⟨.small 0x112c, accept (decode_112c s zca)⟩,
   ⟨.full 0xd0dfa0ef, accept (decode_d0dfa0ef s cfi)⟩,
   ⟨.small 0x752a, accept (decode_752a s zca)⟩,
   ⟨.small 0x9526, accept (decode_9526 s zca)⟩,
   ⟨.small 0x8c2a, accept (decode_8c2a s zca)⟩,
   ⟨.small 0x8556, accept (decode_8556 s zca)⟩,
   ⟨.full 0x0a000593, accept (decode_0a000593 s cfi)⟩,
   ⟨.small 0xf92e, accept (decode_f92e s zca)⟩,
   ⟨.small 0x190c, accept (decode_190c s zca)⟩,
   ⟨.full 0xbe9f20ef, accept (decode_be9f20ef s cfi)⟩,
   ⟨.full 0x013ab023, accept (decode_013ab023 s cfi)⟩,
   ⟨.small 0x99d2, accept (decode_99d2 s zca)⟩,
   ⟨.full 0x032ab023, accept (decode_032ab023 s cfi)⟩,
   ⟨.full 0x008c3283, accept (decode_008c3283 s cfi)⟩,
   ⟨.full 0x005abc23, accept (decode_005abc23 s cfi)⟩,
   ⟨.small 0x4289, accept (decode_4289 s zca)⟩,
   ⟨.full 0x0e590e63, accept (decode_0e590e63 s cfi)⟩,
   ⟨.full 0x00591293, accept (decode_00591293 s cfi)⟩,
   ⟨.full 0x0c32e293, accept (decode_0c32e293 s cfi)⟩,
   ⟨.full 0x00598023, accept (decode_00598023 s cfi)⟩,
   ⟨.full 0x000980a3, accept (decode_000980a3 s cfi)⟩,
   ⟨.full 0x00098123, accept (decode_00098123 s cfi)⟩,
   ⟨.full 0x000981a3, accept (decode_000981a3 s cfi)⟩,
   ⟨.small 0x4285, accept (decode_4285 s zca)⟩,
   ⟨.full 0x00598223, accept (decode_00598223 s cfi)⟩,
   ⟨.small 0x74b0, accept (decode_74b0 s zca)⟩,
   ⟨.full 0x00c982a3, accept (decode_00c982a3 s cfi)⟩,
   ⟨.full 0x00698513, accept (decode_00698513 s cfi)⟩,
   ⟨.full 0x07048593, accept (decode_07048593 s cfi)⟩,
   ⟨.small 0xca09, accept (decode_ca09 s zca)⟩,
   ⟨.full 0x0005c683, accept (decode_0005c683 s cfi)⟩,
   ⟨.full 0x00d50023, accept (decode_00d50023 s cfi)⟩,
   ⟨.small 0x0585, accept (decode_0585 s zca)⟩,
   ⟨.small 0x0505, accept (decode_0505 s zca)⟩,
   ⟨.small 0x167d, accept (decode_167d s zca)⟩,
   ⟨.small 0xfa6d, accept (decode_fa6d s zca)⟩,
   ⟨.small 0x42a1, accept (decode_42a1 s zca)⟩,
   ⟨.full 0x00550023, accept (decode_00550023 s cfi)⟩,
   ⟨.full 0x06048593, accept (decode_06048593 s cfi)⟩,
   ⟨.small 0x4621, accept (decode_4621 s zca)⟩,
   ⟨.small 0x8b2a, accept (decode_8b2a s zca)⟩,
   ⟨.full 0x08091663, accept (decode_08091663 s cfi)⟩,
   ⟨.full 0x0104b283, accept (decode_0104b283 s cfi)⟩,
   ⟨.full 0x1504b583, accept (decode_1504b583 s cfi)⟩,
   ⟨.full 0x00028363, accept (decode_00028363 s cfi)⟩,
   ⟨.small 0x4581, accept (decode_4581 s zca)⟩,
   ⟨.small 0x855a, accept (decode_855a s zca)⟩,
   ⟨.full 0x498a0313, accept (decode_498a0313 s cfi)⟩,
   ⟨.full 0x41630333, accept (decode_41630333 s cfi)⟩,
   ⟨.full 0x10b36363, accept (decode_10b36363 s cfi)⟩,
   ⟨.small 0x8bae, accept (decode_8bae s zca)⟩,
   ⟨.small 0xf8ae, accept (decode_f8ae s zca)⟩,
   ⟨.small 0xfcb2, accept (decode_fcb2 s zca)⟩,
   ⟨.small 0xe92a, accept (decode_e92a s zca)⟩,
   ⟨.small 0x1888, accept (decode_1888 s zca)⟩,
   ⟨.small 0x18ac, accept (decode_18ac s zca)⟩,
   ⟨.small 0x0110, accept (decode_0110 s zca)⟩,
   ⟨.full 0xa4cf30ef, accept (decode_a4cf30ef s cfi)⟩,
   ⟨.small 0xc111, accept (decode_c111 s zca)⟩,
   ⟨.small 0x9002, ⟨_,decode_9002 s zca,.inr rfl⟩⟩,
   ⟨.small 0x654a, accept (decode_654a s zca)⟩,
   ⟨.small 0x012c, accept (decode_012c s zca)⟩,
   ⟨.small 0x660a, accept (decode_660a s zca)⟩,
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
   ⟨.full 0x0005c783, accept (decode_0005c783 s cfi)⟩,
   ⟨.full 0x00f50023, accept (decode_00f50023 s cfi)⟩,
   ⟨.small 0xbfc5, accept (decode_bfc5 s zca)⟩,
   ⟨.full 0x020b8063, accept (decode_020b8063 s cfi)⟩,
   ⟨.full 0x1484b583, accept (decode_1484b583 s cfi)⟩,
   ⟨.small 0x95e6, accept (decode_95e6 s zca)⟩,
   ⟨.small 0x865e, accept (decode_865e s zca)⟩,
   ⟨.full 0x414b02b3, accept (decode_414b02b3 s cfi)⟩,
   ⟨.full 0x025abc23, accept (decode_025abc23 s cfi)⟩,
   ⟨.small 0x0b09, accept (decode_0b09 s zca)⟩,
   ⟨.small 0xa03d, accept (decode_a03d s zca)⟩,
   ⟨.full 0x7c84b283, accept (decode_7c84b283 s cfi)⟩,
   ⟨.small 0x028a, accept (decode_028a s zca)⟩,
   ⟨.full 0x0432e293, accept (decode_0432e293 s cfi)⟩,
   ⟨.full 0x00198513, accept (decode_00198513 s cfi)⟩,
   ⟨.full 0x018ab283, accept (decode_018ab283 s cfi)⟩,
   ⟨.full 0x0182d313, accept (decode_0182d313 s cfi)⟩,
   ⟨.full 0x006b0023, accept (decode_006b0023 s cfi)⟩,
   ⟨.full 0x0102d313, accept (decode_0102d313 s cfi)⟩,
   ⟨.full 0x006b00a3, accept (decode_006b00a3 s cfi)⟩,
   ⟨.full 0x0082d313, accept (decode_0082d313 s cfi)⟩,
   ⟨.full 0x006b0123, accept (decode_006b0123 s cfi)⟩,
   ⟨.full 0x005b01a3, accept (decode_005b01a3 s cfi)⟩,
   ⟨.small 0x0b11, accept (decode_0b11 s zca)⟩,
   ⟨.full 0x413b02b3, accept (decode_413b02b3 s cfi)⟩,
   ⟨.full 0x005ab423, accept (decode_005ab423 s cfi)⟩,
   ⟨.small 0x86d2, accept (decode_86d2 s zca)⟩,
   ⟨.full 0x419482b3, accept (decode_419482b3 s cfi)⟩,
   ⟨.small 0xf896, accept (decode_f896 s zca)⟩,
   ⟨.full 0x419c02b3, accept (decode_419c02b3 s cfi)⟩,
   ⟨.small 0xfc96, accept (decode_fc96 s zca)⟩,
   ⟨.full 0x40db02b3, accept (decode_40db02b3 s cfi)⟩,
   ⟨.small 0xe116, accept (decode_e116 s zca)⟩,
   ⟨.small 0x8566, accept (decode_8566 s zca)⟩,
   ⟨.small 0x188c, accept (decode_188c s zca)⟩,
   ⟨.small 0x8656, accept (decode_8656 s zca)⟩,
   ⟨.small 0x0138, accept (decode_0138 s zca)⟩,
   ⟨.full 0x1b2000ef, accept (decode_1b2000ef s cfi)⟩,
   ⟨.small 0x62aa, accept (decode_62aa s zca)⟩,
   ⟨.full 0x00028963, accept (decode_00028963 s cfi)⟩,
   ⟨.full 0x005ab823, accept (decode_005ab823 s cfi)⟩,
   ⟨.small 0x0285, accept (decode_0285 s zca)⟩,
   ⟨.full 0x005c3423, accept (decode_005c3423 s cfi)⟩,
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
   ⟨.small 0x6129, accept (decode_6129 s zca)⟩,
   ⟨.small 0x8082, accept (decode_8082 s zca)⟩]

theorem coverage :
    ∀ off ∈ rvSites, encoding off ∈ dictionary ∧ off % 2 = 0 ∧
      off + 4 ≤ (fetchImage .linuxRV).length := by
  have test : (rvSites.all fun off =>
      decide (encoding off ∈ dictionary ∧ off % 2 = 0 ∧
        off + 4 ≤ (fetchImage .linuxRV).length)) = true := by decide +kernel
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

end Quic.PacketBuild.RISCV64
