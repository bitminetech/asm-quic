import Proofs.QuicHeapAllocRISCV64Step
import Proofs.QuicHeapAllocRegion

noncomputable section
namespace Quic.HeapAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

theorem state_read {load : Load .linuxRV} {a : Invocation} (entry : LoadedEntry load a)
    {off : Nat} (bound : off + 8 ≤ a.extent) (align : off % 8 = 0) :
    let p := buffers load.actualEntry a
    siteRead p (p.state + BitVec.ofNat 64 off) 8 := by
  dsimp only
  let p := buffers load.actualEntry a
  have size : off + 8 ≤ p.extent := bound
  have fit := stateFits entry.leases size (by decide)
  have addressNat : (p.state + BitVec.ofNat 64 off).toNat = p.state.toNat + off :=
    offset_nat (entry.leases.valid (buffers load.actualEntry a).stateRegion (by simp)) size (by decide)
  have stateAlign : p.state.toNat % 8 = 0 := entry.leases.aligned (buffers load.actualEntry a).state (by simp)
  change siteRead p (p.state + BitVec.ofNat 64 off) 8
  exact ⟨rfl, by rw [addressNat]; omega, Or.inl fit⟩

theorem request_read {load : Load .linuxRV} {a : Invocation} (entry : LoadedEntry load a) :
    let p := buffers load.actualEntry a
    siteRead p p.requested 8 := by
  dsimp only
  exact ⟨rfl, entry.leases.aligned _ (by simp), Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
theorem entry_loads {load : Load .linuxRV} {a : Invocation} (entry : LoadedEntry load a) :
    let p := buffers load.actualEntry a
    let heapBytes := mappedBytes (mapping a a.initial) (p.state + 952) 8
    let s := regStep p.entry 0 a.initial 13 heapBytes
    let request := mappedBytes (mapping a s) p.requested 8
    let t := regStep p.entry 4 s 11 request
    Steps p.entry [⟨address p.entry 0, 4, some (.read, p.state + 952, 8)⟩,
      ⟨address p.entry 4, 4, some (.read, p.requested, 8)⟩] a.initial t ∧
    At (a := a) load t 8 ∧ HasWord t 13 heapBytes ∧ HasWord t 11 request := by
  dsimp only
  let p := buffers load.actualEntry a
  obtain ⟨heap⟩ := entry.heap
  have bound : 952 + 8 ≤ a.extent := by
    have limits := heap.containsHeap
    change fixedBytes ≤ heap.start ∧ heap.start + blockBytes heap.top ≤ a.extent at limits
    simp only [fixedBytes] at limits
    omega
  have stateWord : HasWord a.initial 10 p.state := entry.stateReg
  have reqWord : HasWord a.initial 11 p.requested := entry.requestReg
  have init : At (a := a) load a.initial 0 :=
    ⟨by simpa [address] using entry.pc, resident_refl _ _, KeepsRegs.refl _⟩
  obtain ⟨first, at4⟩ := one_load8 entry (src := 10) (dst := 13) init
    (by decide) (by decide) (by decide) p.state stateWord 952 (p.state + 952) rfl rfl
    (state_read entry bound (by decide))
  have reqAfter := regStep_keeps reqWord (n := 13) (off := 0) (base := load.actualEntry)
    (k := 11) (v := mappedBytes (mapping a a.initial) (p.state + 952) 8) (by decide) (by decide) (by decide)
  obtain ⟨second, at8⟩ := one_load8 entry (src := 11) (dst := 11) at4
    (by decide) (by decide) (by decide) p.requested reqAfter 0 p.requested rfl
    (by change p.requested + 0#64 = p.requested; simp) (request_read entry)
  let sz := mappedBytes (mapping a a.initial) (p.state + 952) 8
  let s := regStep p.entry 0 a.initial 13 sz
  let n := mappedBytes (mapping a s) p.requested 8
  let t := regStep p.entry 4 s 11 n
  have firstWord : HasWord s 13 sz := word_set (n := 13) (by decide) sz
  have secondWord : HasWord t 11 n := word_set (n := 11) (by decide) n
  have reqReg : reg s .x11 = p.requested := by
    unfold reg
    have seen : s.regs.get? .x11 = some p.requested := word_seen reqAfter (by decide : 11 ≠ 0)
    rw [seen]
    rfl
  refine ⟨?_, ?_, ?_, secondWord⟩
  · have run := steps_append first second
    have show0 : observe (address p.entry 0) 0 a.initial =
        ⟨address p.entry 0, 4, some (.read, p.state + 952, 8)⟩ := rfl
    have show4 : observe (address p.entry 4) 4 s =
        ⟨address p.entry 4, 4, some (.read, p.requested, 8)⟩ := by
      unfold observe
      rw [reqReg]
    have actual : Steps p.entry [observe (address p.entry 0) 0 a.initial,
        observe (address p.entry 4) 4 s] a.initial t := by
      exact run
    rwa [show0, show4] at actual
  · exact at8
  · exact regStep_keeps (n := 11) (k := 13) (v := n) firstWord (by decide) (by decide) (by decide)

end Quic.HeapAlloc.RISCV64
