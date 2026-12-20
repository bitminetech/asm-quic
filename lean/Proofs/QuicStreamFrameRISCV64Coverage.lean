import Proofs.QuicStreamFrameRISCV64Decode

noncomputable section
namespace Quic.StreamFrame.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.StreamFrame.Registered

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
  [.small 0x7151, .small 0xe006, .small 0xe422, .small 0xe826,
   .small 0xec4a, .small 0xf04e, .small 0xf452, .small 0xf856,
   .small 0xfc5a, .small 0xe0de, .small 0xe4e2, .small 0xe8e6,
   .small 0xecea, .small 0xf0ee, .small 0x8caa, .small 0x892e,
   .small 0x8a32, .small 0x8ab6, .small 0x89ba, .small 0x8bbe,
   .full 0x020a3483, .small 0x94e6, .full 0x028a0c13, .small 0x4285,
   .small 0xf196, .small 0x8526, .full 0x028a8593, .small 0x8662,
   .small 0x1194, .small 0x11b8, .full 0xe6ffe0ef, .small 0x752e,
   .full 0x12050763, .full 0x000a3283, .full 0x0302d293, .full 0x12029963,
   .full 0x008a3283, .full 0x010a3303, .full 0x0062e2b3, .full 0x10028963,
   .small 0x42a1, .small 0xf896, .full 0x02090513, .small 0x188c,
   .small 0x18b0, .full 0xebdf10ef, .small 0xc111, .small 0xa231,
   .small 0x8552, .small 0x0130, .full 0xeaff10ef, .small 0xa8fd,
   .small 0x7b66, .small 0x62aa, .small 0x9b16, .small 0x0b0d,
   .full 0x030a3283, .full 0x038a3303, .full 0x0f62e463, .full 0x416283b3,
   .full 0x008a3e03, .full 0x010a3c03, .full 0x0183f663, .full 0x0c038a63,
   .small 0x8c1e, .small 0x4e01, .small 0xf572, .small 0xed62,
   .small 0x929a, .full 0x006b03b3, .small 0x9b62, .small 0xed96,
   .small 0xf19e, .small 0x0928, .small 0x110c, .full 0xec7f10ef,
   .small 0xe196, .small 0xe5e2, .full 0x000cb283, .small 0xe996,
   .small 0x854a, .small 0x85e6, .small 0x0190, .small 0x0994,
   .small 0x874e, .full 0x0da000ef, .small 0xed51, .small 0x999a,
   .small 0x732a, .full 0x00e36293, .full 0x00598023, .small 0x0985,
   .small 0x010c, .small 0x7666, .full 0x0005c503, .full 0x00a98023,
   .small 0x0585, .small 0x167d, .small 0xfa6d, .small 0x090c,
   .small 0x662a, .full 0x0a014503, .full 0x0a114503, .full 0x00a980a3,
   .small 0x4289, .full 0x0a510823, .full 0x0a6108a3, .full 0x00096283,
   .full 0x0a511923, .full 0x018a6283, .small 0xdb16, .full 0x030c1313,
   .small 0xfd16, .small 0x8556, .small 0x190c, .full 0xdf1fe0ef,
   .full 0x028a8513, .full 0xdd9fe0ef, .full 0x018bb023, .full 0x016bb423,
   .small 0xa811, .full 0x000bb023, .full 0x000bb423, .small 0x4501,
   .small 0xa021, .small 0x4505, .small 0xa011, .small 0x4509,
   .small 0x6082, .small 0x6422, .small 0x64c2, .small 0x6962,
   .small 0x7982, .small 0x7a22, .small 0x7ac2, .small 0x7b62,
   .small 0x6b86, .small 0x6c26, .small 0x6cc6, .small 0x6d66,
   .small 0x7d86, .small 0x616d, .small 0x8082]

private def certified (s : RAMMachine)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    List {bits : Encoding // Accepted s bits} :=
  [⟨.small 0x7151, decode_7151 s zca⟩,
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
   ⟨.small 0x892e, decode_892e s zca⟩,
   ⟨.small 0x8a32, decode_8a32 s zca⟩,
   ⟨.small 0x8ab6, decode_8ab6 s zca⟩,
   ⟨.small 0x89ba, decode_89ba s zca⟩,
   ⟨.small 0x8bbe, decode_8bbe s zca⟩,
   ⟨.full 0x020a3483, decode_020a3483 s cfi⟩,
   ⟨.small 0x94e6, decode_94e6 s zca⟩,
   ⟨.full 0x028a0c13, decode_028a0c13 s cfi⟩,
   ⟨.small 0x4285, decode_4285 s zca⟩,
   ⟨.small 0xf196, decode_f196 s zca⟩,
   ⟨.small 0x8526, decode_8526 s zca⟩,
   ⟨.full 0x028a8593, decode_028a8593 s cfi⟩,
   ⟨.small 0x8662, decode_8662 s zca⟩,
   ⟨.small 0x1194, decode_1194 s zca⟩,
   ⟨.small 0x11b8, decode_11b8 s zca⟩,
   ⟨.full 0xe6ffe0ef, decode_e6ffe0ef s cfi⟩,
   ⟨.small 0x752e, decode_752e s zca⟩,
   ⟨.full 0x12050763, decode_12050763 s cfi⟩,
   ⟨.full 0x000a3283, decode_000a3283 s cfi⟩,
   ⟨.full 0x0302d293, decode_0302d293 s cfi⟩,
   ⟨.full 0x12029963, decode_12029963 s cfi⟩,
   ⟨.full 0x008a3283, decode_008a3283 s cfi⟩,
   ⟨.full 0x010a3303, decode_010a3303 s cfi⟩,
   ⟨.full 0x0062e2b3, decode_0062e2b3 s cfi⟩,
   ⟨.full 0x10028963, decode_10028963 s cfi⟩,
   ⟨.small 0x42a1, decode_42a1 s zca⟩,
   ⟨.small 0xf896, decode_f896 s zca⟩,
   ⟨.full 0x02090513, decode_02090513 s cfi⟩,
   ⟨.small 0x188c, decode_188c s zca⟩,
   ⟨.small 0x18b0, decode_18b0 s zca⟩,
   ⟨.full 0xebdf10ef, decode_ebdf10ef s cfi⟩,
   ⟨.small 0xc111, decode_c111 s zca⟩,
   ⟨.small 0xa231, decode_a231 s zca⟩,
   ⟨.small 0x8552, decode_8552 s zca⟩,
   ⟨.small 0x0130, decode_0130 s zca⟩,
   ⟨.full 0xeaff10ef, decode_eaff10ef s cfi⟩,
   ⟨.small 0xa8fd, decode_a8fd s zca⟩,
   ⟨.small 0x7b66, decode_7b66 s zca⟩,
   ⟨.small 0x62aa, decode_62aa s zca⟩,
   ⟨.small 0x9b16, decode_9b16 s zca⟩,
   ⟨.small 0x0b0d, decode_0b0d s zca⟩,
   ⟨.full 0x030a3283, decode_030a3283 s cfi⟩,
   ⟨.full 0x038a3303, decode_038a3303 s cfi⟩,
   ⟨.full 0x0f62e463, decode_0f62e463 s cfi⟩,
   ⟨.full 0x416283b3, decode_416283b3 s cfi⟩,
   ⟨.full 0x008a3e03, decode_008a3e03 s cfi⟩,
   ⟨.full 0x010a3c03, decode_010a3c03 s cfi⟩,
   ⟨.full 0x0183f663, decode_0183f663 s cfi⟩,
   ⟨.full 0x0c038a63, decode_0c038a63 s cfi⟩,
   ⟨.small 0x8c1e, decode_8c1e s zca⟩,
   ⟨.small 0x4e01, decode_4e01 s zca⟩,
   ⟨.small 0xf572, decode_f572 s zca⟩,
   ⟨.small 0xed62, decode_ed62 s zca⟩,
   ⟨.small 0x929a, decode_929a s zca⟩,
   ⟨.full 0x006b03b3, decode_006b03b3 s cfi⟩,
   ⟨.small 0x9b62, decode_9b62 s zca⟩,
   ⟨.small 0xed96, decode_ed96 s zca⟩,
   ⟨.small 0xf19e, decode_f19e s zca⟩,
   ⟨.small 0x0928, decode_0928 s zca⟩,
   ⟨.small 0x110c, decode_110c s zca⟩,
   ⟨.full 0xec7f10ef, decode_ec7f10ef s cfi⟩,
   ⟨.small 0xe196, decode_e196 s zca⟩,
   ⟨.small 0xe5e2, decode_e5e2 s zca⟩,
   ⟨.full 0x000cb283, decode_000cb283 s cfi⟩,
   ⟨.small 0xe996, decode_e996 s zca⟩,
   ⟨.small 0x854a, decode_854a s zca⟩,
   ⟨.small 0x85e6, decode_85e6 s zca⟩,
   ⟨.small 0x0190, decode_0190 s zca⟩,
   ⟨.small 0x0994, decode_0994 s zca⟩,
   ⟨.small 0x874e, decode_874e s zca⟩,
   ⟨.full 0x0da000ef, decode_0da000ef s cfi⟩,
   ⟨.small 0xed51, decode_ed51 s zca⟩,
   ⟨.small 0x999a, decode_999a s zca⟩,
   ⟨.small 0x732a, decode_732a s zca⟩,
   ⟨.full 0x00e36293, decode_00e36293 s cfi⟩,
   ⟨.full 0x00598023, decode_00598023 s cfi⟩,
   ⟨.small 0x0985, decode_0985 s zca⟩,
   ⟨.small 0x010c, decode_010c s zca⟩,
   ⟨.small 0x7666, decode_7666 s zca⟩,
   ⟨.full 0x0005c503, decode_0005c503 s cfi⟩,
   ⟨.full 0x00a98023, decode_00a98023 s cfi⟩,
   ⟨.small 0x0585, decode_0585 s zca⟩,
   ⟨.small 0x167d, decode_167d s zca⟩,
   ⟨.small 0xfa6d, decode_fa6d s zca⟩,
   ⟨.small 0x090c, decode_090c s zca⟩,
   ⟨.small 0x662a, decode_662a s zca⟩,
   ⟨.full 0x0a014503, decode_0a014503 s cfi⟩,
   ⟨.full 0x0a114503, decode_0a114503 s cfi⟩,
   ⟨.full 0x00a980a3, decode_00a980a3 s cfi⟩,
   ⟨.small 0x4289, decode_4289 s zca⟩,
   ⟨.full 0x0a510823, decode_0a510823 s cfi⟩,
   ⟨.full 0x0a6108a3, decode_0a6108a3 s cfi⟩,
   ⟨.full 0x00096283, decode_00096283 s cfi⟩,
   ⟨.full 0x0a511923, decode_0a511923 s cfi⟩,
   ⟨.full 0x018a6283, decode_018a6283 s cfi⟩,
   ⟨.small 0xdb16, decode_db16 s zca⟩,
   ⟨.full 0x030c1313, decode_030c1313 s cfi⟩,
   ⟨.small 0xfd16, decode_fd16 s zca⟩,
   ⟨.small 0x8556, decode_8556 s zca⟩,
   ⟨.small 0x190c, decode_190c s zca⟩,
   ⟨.full 0xdf1fe0ef, decode_df1fe0ef s cfi⟩,
   ⟨.full 0x028a8513, decode_028a8513 s cfi⟩,
   ⟨.full 0xdd9fe0ef, decode_dd9fe0ef s cfi⟩,
   ⟨.full 0x018bb023, decode_018bb023 s cfi⟩,
   ⟨.full 0x016bb423, decode_016bb423 s cfi⟩,
   ⟨.small 0xa811, decode_a811 s zca⟩,
   ⟨.full 0x000bb023, decode_000bb023 s cfi⟩,
   ⟨.full 0x000bb423, decode_000bb423 s cfi⟩,
   ⟨.small 0x4501, decode_4501 s zca⟩,
   ⟨.small 0xa021, decode_a021 s zca⟩,
   ⟨.small 0x4505, decode_4505 s zca⟩,
   ⟨.small 0xa011, decode_a011 s zca⟩,
   ⟨.small 0x4509, decode_4509 s zca⟩,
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
   ⟨.small 0x616d, decode_616d s zca⟩,
   ⟨.small 0x8082, decode_8082 s zca⟩]

private theorem coverage :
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

end Quic.StreamFrame.RISCV64
