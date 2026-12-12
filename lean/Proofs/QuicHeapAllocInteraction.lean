import Proofs.QuicHeapAllocARM64Interaction
import Expected.QuicHeapAllocX86
import Expected.QuicHeapAllocRISCV64

noncomputable section

namespace Quic.HeapAlloc.X86_64
open Registered

theorem no_interaction {os : OS} {load : Quic.Put24.Contract.Load os.profile}
    {s : Invocation} {t : X86.Cpu} {events : List Event}
    (run : (registered os).run load s events t) :
    (registered os).externalActions load events = [] := by
  obtain ⟨steps, ret⟩ := run
  clear ret
  generalize firstEq : s.initial = start at steps
  clear firstEq
  induction steps with
  | nil => rfl
  | @next first _ off _ tail site _ _ _ _ ih =>
    have mem : (observe load.actualEntry off first).pc ∈ sites.map (addr load.actualEntry) :=
      List.mem_map.mpr ⟨off, site, rfl⟩
    simp only [registered] at ⊢ ih
    rw [List.filterMap_cons, if_pos mem]
    exact ih

end Quic.HeapAlloc.X86_64

namespace Quic.HeapAlloc.RISCV64
open Registered Quic.RISCV64.LinuxRAM

theorem no_interaction {load : Quic.Put24.Contract.Load .linuxRV}
    {s : Invocation} {t : Invocation × RAMMachine} {events : List Event}
    (run : registered.run load s events t) :
    registered.externalActions load events = [] := by
  obtain ⟨_, steps, _⟩ := run
  generalize firstEq : s.initial = start at steps
  generalize lastEq : t.2 = finish at steps
  clear firstEq lastEq
  induction steps with
  | nil => rfl
  | @next first _ _ off tail site _ _ _ ih =>
    have mem : (observe (load.actualEntry + BitVec.ofNat 64 off) off first).pc ∈
        sites.map (fun j => load.actualEntry + BitVec.ofNat 64 j) :=
      List.mem_map.mpr ⟨off, site, rfl⟩
    simp only [registered] at ⊢ ih
    rw [List.filterMap_cons, if_pos mem]
    exact ih

end Quic.HeapAlloc.RISCV64
