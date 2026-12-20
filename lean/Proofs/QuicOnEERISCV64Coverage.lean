import Proofs.QuicOnEERISCV64Decode

noncomputable section
namespace Quic.OnEE.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnEE.Registered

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
  [.small 0x7175, .small 0xe006, .small 0xe422, .small 0xe826,
   .small 0xec4a, .small 0xf04e, .small 0xf452, .small 0xf856,
   .small 0xfc5a, .small 0xe0de, .small 0xe4e2, .small 0xe8e6,
   .small 0xecea, .small 0xf0ee, .small 0x8a2e, .small 0x4a81,
   .full 0x12a5ea63, .full 0x40a58633, .small 0x4689, .full 0x12d66563,
   .small 0xe52a, .full 0x00054703, .full 0x06e10823, .full 0x00154703,
   .full 0x06e108a3, .small 0xfcb6, .small 0x1888, .small 0x18ac,
   .small 0x0110, .full 0xfa9fd0ef, .full 0x10051463, .small 0x652a,
   .small 0x0509, .small 0x658a, .full 0x40aa02b3, .full 0x0eb29d63,
   .small 0x89aa, .full 0x0d49ff63, .small 0x854e, .small 0x85d2,
   .full 0x0ea5e663, .full 0x0ed66163, .full 0xf61fd0ef, .small 0xe161,
   .small 0x8b2e, .full 0x0aa5ea63, .full 0x0ad66563, .full 0xf29fd0ef,
   .small 0xe541, .full 0x06b2ee63, .full 0x00b50bb3, .small 0x89de,
   .small 0x42c1, .full 0x045b1263, .small 0x42a5, .full 0x06559863,
   .small 0xf8ae, .small 0x82ae, .small 0x6309, .full 0xf5830313,
   .small 0x936a, .small 0x839a, .full 0x00028a63, .full 0x00054e03,
   .full 0x01c38023, .small 0x0505, .small 0x0385, .small 0x12fd,
   .small 0xb7fd, .small 0x851a, .small 0x188c, .small 0x18b0,
   .full 0x07a000ef, .small 0x7566, .small 0xcd1d, .full 0x001af513,
   .small 0xe90d, .small 0x0a85, .small 0xbf2d, .full 0x03900293,
   .full 0xf25b1ae3, .full 0x002af593, .small 0xe185, .small 0x8c2a,
   .small 0x895e, .small 0x0a89, .small 0xb715, .small 0xcd01,
   .full 0x002af513, .small 0x8562, .small 0x85ca, .full 0x932ff0ef,
   .small 0xa809, .full 0x13200513, .small 0xa031, .full 0x17800513,
   .small 0xa019, .full 0x16d00513, .small 0x6082, .small 0x6422,
   .small 0x64c2, .small 0x6962, .small 0x7982, .small 0x7a22,
   .small 0x7ac2, .small 0x7b62, .small 0x6b86, .small 0x6c26,
   .small 0x6cc6, .small 0x6d66, .small 0x7d86, .small 0x6149,
   .small 0x8082]

private def certified (s : RAMMachine)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    List {bits : Encoding // Accepted s bits} :=
  [⟨.small 0x7175, decode_7175 s zca⟩,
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
   ⟨.small 0x8a2e, decode_8a2e s zca⟩,
   ⟨.small 0x4a81, decode_4a81 s zca⟩,
   ⟨.full 0x12a5ea63, decode_12a5ea63 s cfi⟩,
   ⟨.full 0x40a58633, decode_40a58633 s cfi⟩,
   ⟨.small 0x4689, decode_4689 s zca⟩,
   ⟨.full 0x12d66563, decode_12d66563 s cfi⟩,
   ⟨.small 0xe52a, decode_e52a s zca⟩,
   ⟨.full 0x00054703, decode_00054703 s cfi⟩,
   ⟨.full 0x06e10823, decode_06e10823 s cfi⟩,
   ⟨.full 0x00154703, decode_00154703 s cfi⟩,
   ⟨.full 0x06e108a3, decode_06e108a3 s cfi⟩,
   ⟨.small 0xfcb6, decode_fcb6 s zca⟩,
   ⟨.small 0x1888, decode_1888 s zca⟩,
   ⟨.small 0x18ac, decode_18ac s zca⟩,
   ⟨.small 0x0110, decode_0110 s zca⟩,
   ⟨.full 0xfa9fd0ef, decode_fa9fd0ef s cfi⟩,
   ⟨.full 0x10051463, decode_10051463 s cfi⟩,
   ⟨.small 0x652a, decode_652a s zca⟩,
   ⟨.small 0x0509, decode_0509 s zca⟩,
   ⟨.small 0x658a, decode_658a s zca⟩,
   ⟨.full 0x40aa02b3, decode_40aa02b3 s cfi⟩,
   ⟨.full 0x0eb29d63, decode_0eb29d63 s cfi⟩,
   ⟨.small 0x89aa, decode_89aa s zca⟩,
   ⟨.full 0x0d49ff63, decode_0d49ff63 s cfi⟩,
   ⟨.small 0x854e, decode_854e s zca⟩,
   ⟨.small 0x85d2, decode_85d2 s zca⟩,
   ⟨.full 0x0ea5e663, decode_0ea5e663 s cfi⟩,
   ⟨.full 0x0ed66163, decode_0ed66163 s cfi⟩,
   ⟨.full 0xf61fd0ef, decode_f61fd0ef s cfi⟩,
   ⟨.small 0xe161, decode_e161 s zca⟩,
   ⟨.small 0x8b2e, decode_8b2e s zca⟩,
   ⟨.full 0x0aa5ea63, decode_0aa5ea63 s cfi⟩,
   ⟨.full 0x0ad66563, decode_0ad66563 s cfi⟩,
   ⟨.full 0xf29fd0ef, decode_f29fd0ef s cfi⟩,
   ⟨.small 0xe541, decode_e541 s zca⟩,
   ⟨.full 0x06b2ee63, decode_06b2ee63 s cfi⟩,
   ⟨.full 0x00b50bb3, decode_00b50bb3 s cfi⟩,
   ⟨.small 0x89de, decode_89de s zca⟩,
   ⟨.small 0x42c1, decode_42c1 s zca⟩,
   ⟨.full 0x045b1263, decode_045b1263 s cfi⟩,
   ⟨.small 0x42a5, decode_42a5 s zca⟩,
   ⟨.full 0x06559863, decode_06559863 s cfi⟩,
   ⟨.small 0xf8ae, decode_f8ae s zca⟩,
   ⟨.small 0x82ae, decode_82ae s zca⟩,
   ⟨.small 0x6309, decode_6309 s zca⟩,
   ⟨.full 0xf5830313, decode_f5830313 s cfi⟩,
   ⟨.small 0x936a, decode_936a s zca⟩,
   ⟨.small 0x839a, decode_839a s zca⟩,
   ⟨.full 0x00028a63, decode_00028a63 s cfi⟩,
   ⟨.full 0x00054e03, decode_00054e03 s cfi⟩,
   ⟨.full 0x01c38023, decode_01c38023 s cfi⟩,
   ⟨.small 0x0505, decode_0505 s zca⟩,
   ⟨.small 0x0385, decode_0385 s zca⟩,
   ⟨.small 0x12fd, decode_12fd s zca⟩,
   ⟨.small 0xb7fd, decode_b7fd s zca⟩,
   ⟨.small 0x851a, decode_851a s zca⟩,
   ⟨.small 0x188c, decode_188c s zca⟩,
   ⟨.small 0x18b0, decode_18b0 s zca⟩,
   ⟨.full 0x07a000ef, decode_07a000ef s cfi⟩,
   ⟨.small 0x7566, decode_7566 s zca⟩,
   ⟨.small 0xcd1d, decode_cd1d s zca⟩,
   ⟨.full 0x001af513, decode_001af513 s cfi⟩,
   ⟨.small 0xe90d, decode_e90d s zca⟩,
   ⟨.small 0x0a85, decode_0a85 s zca⟩,
   ⟨.small 0xbf2d, decode_bf2d s zca⟩,
   ⟨.full 0x03900293, decode_03900293 s cfi⟩,
   ⟨.full 0xf25b1ae3, decode_f25b1ae3 s cfi⟩,
   ⟨.full 0x002af593, decode_002af593 s cfi⟩,
   ⟨.small 0xe185, decode_e185 s zca⟩,
   ⟨.small 0x8c2a, decode_8c2a s zca⟩,
   ⟨.small 0x895e, decode_895e s zca⟩,
   ⟨.small 0x0a89, decode_0a89 s zca⟩,
   ⟨.small 0xb715, decode_b715 s zca⟩,
   ⟨.small 0xcd01, decode_cd01 s zca⟩,
   ⟨.full 0x002af513, decode_002af513 s cfi⟩,
   ⟨.small 0x8562, decode_8562 s zca⟩,
   ⟨.small 0x85ca, decode_85ca s zca⟩,
   ⟨.full 0x932ff0ef, decode_932ff0ef s cfi⟩,
   ⟨.small 0xa809, decode_a809 s zca⟩,
   ⟨.full 0x13200513, decode_13200513 s cfi⟩,
   ⟨.small 0xa031, decode_a031 s zca⟩,
   ⟨.full 0x17800513, decode_17800513 s cfi⟩,
   ⟨.small 0xa019, decode_a019 s zca⟩,
   ⟨.full 0x16d00513, decode_16d00513 s cfi⟩,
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
   ⟨.small 0x6149, decode_6149 s zca⟩,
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

end Quic.OnEE.RISCV64
