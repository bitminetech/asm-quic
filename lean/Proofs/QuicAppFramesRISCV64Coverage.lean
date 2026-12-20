import Proofs.QuicAppFramesRISCV64Decode

noncomputable section
namespace Quic.AppFrames.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.AppFrames.Registered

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
   .small 0x8d3a, .full 0x00858c13, .full 0x0005b283, .full 0x005c84b3,
   .full 0x0185b283, .full 0x005689b3, .full 0x0105b283, .full 0x00598a33,
   .small 0x8dce, .small 0x42a1, .small 0xfc96, .full 0x0484b283,
   .full 0x0402f293, .full 0x04028563, .full 0x0549f363, .small 0x4285,
   .small 0xf116, .small 0x8526, .full 0x028a8593, .small 0x8662,
   .small 0x1114, .small 0x1138, .full 0xf2cff0ef, .small 0x752a,
   .small 0xc515, .small 0x42f9, .full 0x00598023, .small 0x0985,
   .full 0xfbf2f293, .full 0x0454b423, .small 0x4299, .small 0xe916,
   .small 0xed02, .small 0x8556, .small 0x090c, .full 0xfa6ff0ef,
   .full 0x028a8513, .full 0xf8eff0ef, .small 0x6f91, .full 0x01f2f2b3,
   .full 0x06028263, .full 0x413a0333, .small 0x43a5, .full 0x04736d63,
   .small 0x4281, .full 0xed2ff0ef, .small 0xc121, .small 0x42ed,
   .full 0x00198513, .full 0x7ff48593, .full 0x14958593, .small 0x4621,
   .full 0x0005c683, .full 0x00d50023, .small 0x0585, .small 0x0505,
   .small 0x167d, .small 0xfa6d, .small 0x89aa, .small 0x7ff1,
   .small 0x1ffd, .full 0xf20ff0ef, .full 0x0e04bb03, .small 0x52fd,
   .full 0x065b0763, .full 0x06736263, .full 0xe68ff0ef, .small 0xc529,
   .small 0x42e5, .full 0x0e04b283, .small 0xf896, .small 0x1888,
   .small 0x18ac, .small 0x0110, .full 0xeccf20ef, .small 0x658a,
   .small 0x0130, .full 0x00064683, .full 0x00d98023, .small 0x0605,
   .small 0x15fd, .small 0xf9ed, .full 0x0e54b023, .small 0x42a5,
   .small 0xed5a, .full 0xec4ff0ef, .full 0xeacff0ef, .full 0x0802f293,
   .full 0x06028c63, .full 0x06736763, .full 0xdf2ff0ef, .small 0xc931,
   .small 0x42c1, .full 0x7ff48f93, .full 0x051fb283, .full 0xe52f20ef,
   .full 0xf7f2f293, .small 0x428d, .full 0xe44ff0ef, .full 0xe2cff0ef,
   .full 0x1002f293, .full 0xd72ff0ef, .small 0x42c9, .full 0x079fb283,
   .full 0xdd2f20ef, .full 0xeff2f293, .small 0x4295, .full 0xdc4ff0ef,
   .full 0xdacff0ef, .full 0x089fbb03, .full 0x045b0d63, .small 0x855a,
   .small 0xf92a, .full 0x3a0c8513, .small 0x190c, .small 0x1930,
   .full 0xd0ef20ef, .small 0x756a, .small 0x9566, .full 0x01853b03,
   .full 0x02053283, .small 0x537d, .full 0xfc628ee3, .full 0x419502b3,
   .full 0x419482b3, .full 0x000c3283, .small 0xe116, .full 0x413a02b3,
   .small 0xe516, .full 0x0079f293, .small 0x8566, .small 0x188c,
   .small 0x8656, .full 0xff89f693, .small 0x0938, .full 0x0de000ef,
   .small 0x62ea, .small 0x9996, .small 0xb75d, .full 0x41b982b3,
   .full 0x005d3023, .small 0x4501, .small 0x6082, .small 0x6422,
   .small 0x64c2, .small 0x6962, .small 0x7982, .small 0x7a22,
   .small 0x7ac2, .small 0x7b62, .small 0x6b86, .small 0x6c26,
   .small 0x6cc6, .small 0x6d66, .small 0x7d86, .small 0x6129,
   .small 0x8082]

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
   ⟨.full 0x00858c13, decode_00858c13 s cfi⟩,
   ⟨.full 0x0005b283, decode_0005b283 s cfi⟩,
   ⟨.full 0x005c84b3, decode_005c84b3 s cfi⟩,
   ⟨.full 0x0185b283, decode_0185b283 s cfi⟩,
   ⟨.full 0x005689b3, decode_005689b3 s cfi⟩,
   ⟨.full 0x0105b283, decode_0105b283 s cfi⟩,
   ⟨.full 0x00598a33, decode_00598a33 s cfi⟩,
   ⟨.small 0x8dce, decode_8dce s zca⟩,
   ⟨.small 0x42a1, decode_42a1 s zca⟩,
   ⟨.small 0xfc96, decode_fc96 s zca⟩,
   ⟨.full 0x0484b283, decode_0484b283 s cfi⟩,
   ⟨.full 0x0402f293, decode_0402f293 s cfi⟩,
   ⟨.full 0x04028563, decode_04028563 s cfi⟩,
   ⟨.full 0x0549f363, decode_0549f363 s cfi⟩,
   ⟨.small 0x4285, decode_4285 s zca⟩,
   ⟨.small 0xf116, decode_f116 s zca⟩,
   ⟨.small 0x8526, decode_8526 s zca⟩,
   ⟨.full 0x028a8593, decode_028a8593 s cfi⟩,
   ⟨.small 0x8662, decode_8662 s zca⟩,
   ⟨.small 0x1114, decode_1114 s zca⟩,
   ⟨.small 0x1138, decode_1138 s zca⟩,
   ⟨.full 0xf2cff0ef, decode_f2cff0ef s cfi⟩,
   ⟨.small 0x752a, decode_752a s zca⟩,
   ⟨.small 0xc515, decode_c515 s zca⟩,
   ⟨.small 0x42f9, decode_42f9 s zca⟩,
   ⟨.full 0x00598023, decode_00598023 s cfi⟩,
   ⟨.small 0x0985, decode_0985 s zca⟩,
   ⟨.full 0xfbf2f293, decode_fbf2f293 s cfi⟩,
   ⟨.full 0x0454b423, decode_0454b423 s cfi⟩,
   ⟨.small 0x4299, decode_4299 s zca⟩,
   ⟨.small 0xe916, decode_e916 s zca⟩,
   ⟨.small 0xed02, decode_ed02 s zca⟩,
   ⟨.small 0x8556, decode_8556 s zca⟩,
   ⟨.small 0x090c, decode_090c s zca⟩,
   ⟨.full 0xfa6ff0ef, decode_fa6ff0ef s cfi⟩,
   ⟨.full 0x028a8513, decode_028a8513 s cfi⟩,
   ⟨.full 0xf8eff0ef, decode_f8eff0ef s cfi⟩,
   ⟨.small 0x6f91, decode_6f91 s zca⟩,
   ⟨.full 0x01f2f2b3, decode_01f2f2b3 s cfi⟩,
   ⟨.full 0x06028263, decode_06028263 s cfi⟩,
   ⟨.full 0x413a0333, decode_413a0333 s cfi⟩,
   ⟨.small 0x43a5, decode_43a5 s zca⟩,
   ⟨.full 0x04736d63, decode_04736d63 s cfi⟩,
   ⟨.small 0x4281, decode_4281 s zca⟩,
   ⟨.full 0xed2ff0ef, decode_ed2ff0ef s cfi⟩,
   ⟨.small 0xc121, decode_c121 s zca⟩,
   ⟨.small 0x42ed, decode_42ed s zca⟩,
   ⟨.full 0x00198513, decode_00198513 s cfi⟩,
   ⟨.full 0x7ff48593, decode_7ff48593 s cfi⟩,
   ⟨.full 0x14958593, decode_14958593 s cfi⟩,
   ⟨.small 0x4621, decode_4621 s zca⟩,
   ⟨.full 0x0005c683, decode_0005c683 s cfi⟩,
   ⟨.full 0x00d50023, decode_00d50023 s cfi⟩,
   ⟨.small 0x0585, decode_0585 s zca⟩,
   ⟨.small 0x0505, decode_0505 s zca⟩,
   ⟨.small 0x167d, decode_167d s zca⟩,
   ⟨.small 0xfa6d, decode_fa6d s zca⟩,
   ⟨.small 0x89aa, decode_89aa s zca⟩,
   ⟨.small 0x7ff1, decode_7ff1 s zca⟩,
   ⟨.small 0x1ffd, decode_1ffd s zca⟩,
   ⟨.full 0xf20ff0ef, decode_f20ff0ef s cfi⟩,
   ⟨.full 0x0e04bb03, decode_0e04bb03 s cfi⟩,
   ⟨.small 0x52fd, decode_52fd s zca⟩,
   ⟨.full 0x065b0763, decode_065b0763 s cfi⟩,
   ⟨.full 0x06736263, decode_06736263 s cfi⟩,
   ⟨.full 0xe68ff0ef, decode_e68ff0ef s cfi⟩,
   ⟨.small 0xc529, decode_c529 s zca⟩,
   ⟨.small 0x42e5, decode_42e5 s zca⟩,
   ⟨.full 0x0e04b283, decode_0e04b283 s cfi⟩,
   ⟨.small 0xf896, decode_f896 s zca⟩,
   ⟨.small 0x1888, decode_1888 s zca⟩,
   ⟨.small 0x18ac, decode_18ac s zca⟩,
   ⟨.small 0x0110, decode_0110 s zca⟩,
   ⟨.full 0xeccf20ef, decode_eccf20ef s cfi⟩,
   ⟨.small 0x658a, decode_658a s zca⟩,
   ⟨.small 0x0130, decode_0130 s zca⟩,
   ⟨.full 0x00064683, decode_00064683 s cfi⟩,
   ⟨.full 0x00d98023, decode_00d98023 s cfi⟩,
   ⟨.small 0x0605, decode_0605 s zca⟩,
   ⟨.small 0x15fd, decode_15fd s zca⟩,
   ⟨.small 0xf9ed, decode_f9ed s zca⟩,
   ⟨.full 0x0e54b023, decode_0e54b023 s cfi⟩,
   ⟨.small 0x42a5, decode_42a5 s zca⟩,
   ⟨.small 0xed5a, decode_ed5a s zca⟩,
   ⟨.full 0xec4ff0ef, decode_ec4ff0ef s cfi⟩,
   ⟨.full 0xeacff0ef, decode_eacff0ef s cfi⟩,
   ⟨.full 0x0802f293, decode_0802f293 s cfi⟩,
   ⟨.full 0x06028c63, decode_06028c63 s cfi⟩,
   ⟨.full 0x06736763, decode_06736763 s cfi⟩,
   ⟨.full 0xdf2ff0ef, decode_df2ff0ef s cfi⟩,
   ⟨.small 0xc931, decode_c931 s zca⟩,
   ⟨.small 0x42c1, decode_42c1 s zca⟩,
   ⟨.full 0x7ff48f93, decode_7ff48f93 s cfi⟩,
   ⟨.full 0x051fb283, decode_051fb283 s cfi⟩,
   ⟨.full 0xe52f20ef, decode_e52f20ef s cfi⟩,
   ⟨.full 0xf7f2f293, decode_f7f2f293 s cfi⟩,
   ⟨.small 0x428d, decode_428d s zca⟩,
   ⟨.full 0xe44ff0ef, decode_e44ff0ef s cfi⟩,
   ⟨.full 0xe2cff0ef, decode_e2cff0ef s cfi⟩,
   ⟨.full 0x1002f293, decode_1002f293 s cfi⟩,
   ⟨.full 0xd72ff0ef, decode_d72ff0ef s cfi⟩,
   ⟨.small 0x42c9, decode_42c9 s zca⟩,
   ⟨.full 0x079fb283, decode_079fb283 s cfi⟩,
   ⟨.full 0xdd2f20ef, decode_dd2f20ef s cfi⟩,
   ⟨.full 0xeff2f293, decode_eff2f293 s cfi⟩,
   ⟨.small 0x4295, decode_4295 s zca⟩,
   ⟨.full 0xdc4ff0ef, decode_dc4ff0ef s cfi⟩,
   ⟨.full 0xdacff0ef, decode_dacff0ef s cfi⟩,
   ⟨.full 0x089fbb03, decode_089fbb03 s cfi⟩,
   ⟨.full 0x045b0d63, decode_045b0d63 s cfi⟩,
   ⟨.small 0x855a, decode_855a s zca⟩,
   ⟨.small 0xf92a, decode_f92a s zca⟩,
   ⟨.full 0x3a0c8513, decode_3a0c8513 s cfi⟩,
   ⟨.small 0x190c, decode_190c s zca⟩,
   ⟨.small 0x1930, decode_1930 s zca⟩,
   ⟨.full 0xd0ef20ef, decode_d0ef20ef s cfi⟩,
   ⟨.small 0x756a, decode_756a s zca⟩,
   ⟨.small 0x9566, decode_9566 s zca⟩,
   ⟨.full 0x01853b03, decode_01853b03 s cfi⟩,
   ⟨.full 0x02053283, decode_02053283 s cfi⟩,
   ⟨.small 0x537d, decode_537d s zca⟩,
   ⟨.full 0xfc628ee3, decode_fc628ee3 s cfi⟩,
   ⟨.full 0x419502b3, decode_419502b3 s cfi⟩,
   ⟨.full 0x419482b3, decode_419482b3 s cfi⟩,
   ⟨.full 0x000c3283, decode_000c3283 s cfi⟩,
   ⟨.small 0xe116, decode_e116 s zca⟩,
   ⟨.full 0x413a02b3, decode_413a02b3 s cfi⟩,
   ⟨.small 0xe516, decode_e516 s zca⟩,
   ⟨.full 0x0079f293, decode_0079f293 s cfi⟩,
   ⟨.small 0x8566, decode_8566 s zca⟩,
   ⟨.small 0x188c, decode_188c s zca⟩,
   ⟨.small 0x8656, decode_8656 s zca⟩,
   ⟨.full 0xff89f693, decode_ff89f693 s cfi⟩,
   ⟨.small 0x0938, decode_0938 s zca⟩,
   ⟨.full 0x0de000ef, decode_0de000ef s cfi⟩,
   ⟨.small 0x62ea, decode_62ea s zca⟩,
   ⟨.small 0x9996, decode_9996 s zca⟩,
   ⟨.small 0xb75d, decode_b75d s zca⟩,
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

end Quic.AppFrames.RISCV64
