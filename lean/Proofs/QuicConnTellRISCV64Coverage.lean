import Proofs.QuicConnTellRISCV64Decode

noncomputable section
namespace Quic.ConnTell.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.ConnTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 48000000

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
  [.small 0x7171, .small 0xe006, .small 0xe422, .small 0xe826,
   .small 0xec4a, .small 0xf04e, .small 0xf452, .small 0xf856,
   .small 0xfc5a, .small 0xe0de, .small 0xe4e2, .small 0xe8e6,
   .small 0xecea, .small 0xf0ee, .small 0x8caa, .small 0x6184,
   .small 0x94e6, .small 0x89b2, .small 0x8d36, .full 0x0484b283,
   .full 0x0022f313, .full 0x0a030a63, .full 0x0012f313, .full 0x0a031663,
   .full 0x0084b303, .small 0x4389, .full 0x0a731163, .small 0x856a,
   .small 0x85ce, .small 0x1890, .full 0xcb7f00ef, .small 0x7546,
   .full 0x0d800293, .full 0x1a556263, .small 0x450d, .full 0x0d800593,
   .small 0xe92a, .small 0xed2e, .small 0x090c, .small 0x1110,
   .full 0xc49f00ef, .full 0x18051663, .small 0x750a, .small 0x956a,
   .small 0x892a, .small 0x8566, .small 0x85a6, .full 0x01090613,
   .full 0xe43f00ef, .full 0x0184b283, .full 0x00593c23, .full 0x0104b283,
   .full 0x0012c293, .full 0x02593023, .full 0x0204b283, .full 0x02593423,
   .full 0x03090513, .full 0x02848593, .full 0x02000613, .small 0xf8b2,
   .full 0x833f00ef, .full 0x7ff48f93, .full 0x151fb603, .full 0x04c93823,
   .full 0x05890513, .full 0x7ff48593, .full 0x15958593, .full 0x813f00ef,
   .full 0x0012e293, .full 0xffd2f293, .full 0x0454b423, .full 0x0012f293,
   .full 0x04028763, .full 0x04731263, .full 0x089fb903, .small 0x52fd,
   .full 0x02590b63, .small 0x854a, .small 0xe12a, .full 0x3a0c8513,
   .small 0x010c, .small 0x0130, .full 0xeaff00ef, .small 0x652a,
   .small 0x9566, .full 0x01853903, .full 0x419482b3, .small 0xe116,
   .full 0x0009b283, .small 0xe916, .small 0x866a, .small 0x0934,
   .full 0xf7ffa0ef, .small 0xb7e9, .full 0x0042f313, .full 0x0a030c63,
   .small 0x438d, .full 0x0a736763, .full 0x04031363, .full 0x0104b303,
   .full 0x08031963, .full 0xb9df00ef, .full 0x03000293, .full 0x08556563,
   .small 0x4511, .full 0x03000593, .full 0xb2ff00ef, .small 0xe92d,
   .small 0xa099, .full 0xb63f00ef, .full 0x04556863, .small 0x4515,
   .full 0xaf5f00ef, .small 0xed05, .full 0xcf1f00ef, .full 0x0584b283,
   .full 0x0504b283, .full 0xffb2f293, .small 0x4501, .small 0x6082,
   .small 0x6422, .small 0x64c2, .small 0x6962, .small 0x7982,
   .small 0x7a22, .small 0x7ac2, .small 0x7b62, .small 0x6b86,
   .small 0x6c26, .small 0x6cc6, .small 0x6d66, .small 0x7d86,
   .small 0x614d, .small 0x8082]

private def certified (s : RAMMachine)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    List {bits : Encoding // Accepted s bits} :=
  [⟨.small 0x7171, decode_7171 s zca⟩,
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
   ⟨.small 0x6184, decode_6184 s zca⟩,
   ⟨.small 0x94e6, decode_94e6 s zca⟩,
   ⟨.small 0x89b2, decode_89b2 s zca⟩,
   ⟨.small 0x8d36, decode_8d36 s zca⟩,
   ⟨.full 0x0484b283, decode_0484b283 s cfi⟩,
   ⟨.full 0x0022f313, decode_0022f313 s cfi⟩,
   ⟨.full 0x0a030a63, decode_0a030a63 s cfi⟩,
   ⟨.full 0x0012f313, decode_0012f313 s cfi⟩,
   ⟨.full 0x0a031663, decode_0a031663 s cfi⟩,
   ⟨.full 0x0084b303, decode_0084b303 s cfi⟩,
   ⟨.small 0x4389, decode_4389 s zca⟩,
   ⟨.full 0x0a731163, decode_0a731163 s cfi⟩,
   ⟨.small 0x856a, decode_856a s zca⟩,
   ⟨.small 0x85ce, decode_85ce s zca⟩,
   ⟨.small 0x1890, decode_1890 s zca⟩,
   ⟨.full 0xcb7f00ef, decode_cb7f00ef s cfi⟩,
   ⟨.small 0x7546, decode_7546 s zca⟩,
   ⟨.full 0x0d800293, decode_0d800293 s cfi⟩,
   ⟨.full 0x1a556263, decode_1a556263 s cfi⟩,
   ⟨.small 0x450d, decode_450d s zca⟩,
   ⟨.full 0x0d800593, decode_0d800593 s cfi⟩,
   ⟨.small 0xe92a, decode_e92a s zca⟩,
   ⟨.small 0xed2e, decode_ed2e s zca⟩,
   ⟨.small 0x090c, decode_090c s zca⟩,
   ⟨.small 0x1110, decode_1110 s zca⟩,
   ⟨.full 0xc49f00ef, decode_c49f00ef s cfi⟩,
   ⟨.full 0x18051663, decode_18051663 s cfi⟩,
   ⟨.small 0x750a, decode_750a s zca⟩,
   ⟨.small 0x956a, decode_956a s zca⟩,
   ⟨.small 0x892a, decode_892a s zca⟩,
   ⟨.small 0x8566, decode_8566 s zca⟩,
   ⟨.small 0x85a6, decode_85a6 s zca⟩,
   ⟨.full 0x01090613, decode_01090613 s cfi⟩,
   ⟨.full 0xe43f00ef, decode_e43f00ef s cfi⟩,
   ⟨.full 0x0184b283, decode_0184b283 s cfi⟩,
   ⟨.full 0x00593c23, decode_00593c23 s cfi⟩,
   ⟨.full 0x0104b283, decode_0104b283 s cfi⟩,
   ⟨.full 0x0012c293, decode_0012c293 s cfi⟩,
   ⟨.full 0x02593023, decode_02593023 s cfi⟩,
   ⟨.full 0x0204b283, decode_0204b283 s cfi⟩,
   ⟨.full 0x02593423, decode_02593423 s cfi⟩,
   ⟨.full 0x03090513, decode_03090513 s cfi⟩,
   ⟨.full 0x02848593, decode_02848593 s cfi⟩,
   ⟨.full 0x02000613, decode_02000613 s cfi⟩,
   ⟨.small 0xf8b2, decode_f8b2 s zca⟩,
   ⟨.full 0x833f00ef, decode_833f00ef s cfi⟩,
   ⟨.full 0x7ff48f93, decode_7ff48f93 s cfi⟩,
   ⟨.full 0x151fb603, decode_151fb603 s cfi⟩,
   ⟨.full 0x04c93823, decode_04c93823 s cfi⟩,
   ⟨.full 0x05890513, decode_05890513 s cfi⟩,
   ⟨.full 0x7ff48593, decode_7ff48593 s cfi⟩,
   ⟨.full 0x15958593, decode_15958593 s cfi⟩,
   ⟨.full 0x813f00ef, decode_813f00ef s cfi⟩,
   ⟨.full 0x0012e293, decode_0012e293 s cfi⟩,
   ⟨.full 0xffd2f293, decode_ffd2f293 s cfi⟩,
   ⟨.full 0x0454b423, decode_0454b423 s cfi⟩,
   ⟨.full 0x0012f293, decode_0012f293 s cfi⟩,
   ⟨.full 0x04028763, decode_04028763 s cfi⟩,
   ⟨.full 0x04731263, decode_04731263 s cfi⟩,
   ⟨.full 0x089fb903, decode_089fb903 s cfi⟩,
   ⟨.small 0x52fd, decode_52fd s zca⟩,
   ⟨.full 0x02590b63, decode_02590b63 s cfi⟩,
   ⟨.small 0x854a, decode_854a s zca⟩,
   ⟨.small 0xe12a, decode_e12a s zca⟩,
   ⟨.full 0x3a0c8513, decode_3a0c8513 s cfi⟩,
   ⟨.small 0x010c, decode_010c s zca⟩,
   ⟨.small 0x0130, decode_0130 s zca⟩,
   ⟨.full 0xeaff00ef, decode_eaff00ef s cfi⟩,
   ⟨.small 0x652a, decode_652a s zca⟩,
   ⟨.small 0x9566, decode_9566 s zca⟩,
   ⟨.full 0x01853903, decode_01853903 s cfi⟩,
   ⟨.full 0x419482b3, decode_419482b3 s cfi⟩,
   ⟨.small 0xe116, decode_e116 s zca⟩,
   ⟨.full 0x0009b283, decode_0009b283 s cfi⟩,
   ⟨.small 0xe916, decode_e916 s zca⟩,
   ⟨.small 0x866a, decode_866a s zca⟩,
   ⟨.small 0x0934, decode_0934 s zca⟩,
   ⟨.full 0xf7ffa0ef, decode_f7ffa0ef s cfi⟩,
   ⟨.small 0xb7e9, decode_b7e9 s zca⟩,
   ⟨.full 0x0042f313, decode_0042f313 s cfi⟩,
   ⟨.full 0x0a030c63, decode_0a030c63 s cfi⟩,
   ⟨.small 0x438d, decode_438d s zca⟩,
   ⟨.full 0x0a736763, decode_0a736763 s cfi⟩,
   ⟨.full 0x04031363, decode_04031363 s cfi⟩,
   ⟨.full 0x0104b303, decode_0104b303 s cfi⟩,
   ⟨.full 0x08031963, decode_08031963 s cfi⟩,
   ⟨.full 0xb9df00ef, decode_b9df00ef s cfi⟩,
   ⟨.full 0x03000293, decode_03000293 s cfi⟩,
   ⟨.full 0x08556563, decode_08556563 s cfi⟩,
   ⟨.small 0x4511, decode_4511 s zca⟩,
   ⟨.full 0x03000593, decode_03000593 s cfi⟩,
   ⟨.full 0xb2ff00ef, decode_b2ff00ef s cfi⟩,
   ⟨.small 0xe92d, decode_e92d s zca⟩,
   ⟨.small 0xa099, decode_a099 s zca⟩,
   ⟨.full 0xb63f00ef, decode_b63f00ef s cfi⟩,
   ⟨.full 0x04556863, decode_04556863 s cfi⟩,
   ⟨.small 0x4515, decode_4515 s zca⟩,
   ⟨.full 0xaf5f00ef, decode_af5f00ef s cfi⟩,
   ⟨.small 0xed05, decode_ed05 s zca⟩,
   ⟨.full 0xcf1f00ef, decode_cf1f00ef s cfi⟩,
   ⟨.full 0x0584b283, decode_0584b283 s cfi⟩,
   ⟨.full 0x0504b283, decode_0504b283 s cfi⟩,
   ⟨.full 0xffb2f293, decode_ffb2f293 s cfi⟩,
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
   ⟨.small 0x614d, decode_614d s zca⟩,
   ⟨.small 0x8082, decode_8082 s zca⟩]

theorem coverage :
    ∀ off ∈ rvSites, encoding off ∈ dictionary ∧ off % 2 = 0 ∧
      off + (if off % 4 = 2 ∧ isRVC (halfword off) then 2 else 4) ≤ (fetchImage .linuxRV).length := by
  have test : (rvSites.all fun off =>
      decide (encoding off ∈ dictionary ∧ off % 2 = 0 ∧
        off + (if off % 4 = 2 ∧ isRVC (halfword off) then 2 else 4) ≤ (fetchImage .linuxRV).length)) = true := by decide +kernel
  intro off h
  exact of_decide_eq_true (List.all_eq_true.mp test off h)

include zca cfi in
theorem decoded {off : Nat} (h : off ∈ rvSites) :
    Accepted s (encoding off) ∧ off % 2 = 0 ∧ off + (if off % 4 = 2 ∧ isRVC (halfword off) then 2 else 4) ≤ (fetchImage .linuxRV).length := by
  obtain ⟨mem,even,fit⟩ := coverage off h
  have table : (certified s zca cfi).map Subtype.val = dictionary := by rfl
  rw [← table] at mem
  obtain ⟨item,_,eq⟩ := List.mem_map.mp mem
  exact ⟨eq ▸ item.property, even, fit⟩

end Quic.ConnTell.RISCV64
