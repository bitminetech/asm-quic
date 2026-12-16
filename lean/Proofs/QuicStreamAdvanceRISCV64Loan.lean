import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Unlink
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}

def loanTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 122 [(.write,slot p 16,8)],
   event p 124,
   event p 126]

theorem loanTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ loanTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [loanTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 122 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (stackRoom g 16 8 (by decide) (by decide))
  · apply siteBound g 124 (by decide)
    simp
  · apply siteBound g 126 (by decide)
    simp

theorem heapLoan (e : Loaded l a) (ctl : Control a s) (pc : Located a s 122)
    (view : View (buffers a) (arena a s) m) {off : Nat} (held : Held a s off)
    (small : off < 2^64) :
    ∃ t, Segment a d (loanTrace (buffers a) (streamKey a)) s t ∧
      CallReady a t off ∧ View (buffers a) (arena a t) m := by
  let p := buffers a
  have safe := loanTraceSafe e.geometry (tableFit a)
  have g := e.geometry
  let m := bytes a s
  let s34 := s
  have pc34 := locate e ctl pc
  have w34_2 := ctl.sp
  have w34_6 := held.offset
  have w34_10 := held.state
  have m34 : bytes a s34 = m := rfl
  obtain ⟨s38,run38,pc38,m38,w38_2,w38_10⟩ :
      ∃ u, Tracked l.actualEntry a.callee.actualEntry [event p 122 [(.write,slot p 16,8)]] s34 u ∧
        At (a := a) l u 124 ∧ bytes a u = written (m) (slot p 16) (BitVec.ofNat 64 off) ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) := by
    have step := one_store8 (base := 2) (src := 6) e pc34 (by decide) (by decide) (by decide) (frame p) (BitVec.ofNat 64 off) (slot p 16) w34_2 w34_6
      16 (by rfl) (by rfl) (stackScope e 16 (by decide) (by decide)).2 (stackScope e 16 (by decide) (by decide)).2.2.1
    have obs : observe (address l.actualEntry 122) 122 s34 = event p 122 [(.write,slot p 16,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s34.regs.get? .x2 = some (frame p) := w34_2
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := storeBytes e (stackFit e.geometry (d := 16) (by decide)).2.2 (stackScope e 16 (by decide) (by decide)).2 122 (BitVec.ofNat 64 off) m34
    exact ⟨_,run,pc,mem,store_keeps w34_2 (by decide) (by decide),
      store_keeps w34_10 (by decide) (by decide)⟩
  obtain ⟨s40,run40,pc40,m40,w40_2,w40_10,w40_11⟩ :
      ∃ u, Tracked l.actualEntry a.callee.actualEntry [event p 124] s38 u ∧
        At (a := a) l u 126 ∧ bytes a u = written (m) (slot p 16) (BitVec.ofNat 64 off) ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 11 (nestedOffset p) := by
    have step := one_addi (src := 2) (dst := 11) e pc38 (by decide) (by decide) (by decide) (frame p) w38_2 (16) (by rfl)
    have obs : observe (address l.actualEntry 124) 124 s38 = event p 124 := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 124 s38 11 ((frame p) + sign_extend (m := 64) (16 : BitVec 12))) (t := s38) rfl).trans m38
    have fresh := word_set (s := s38) (n := 11) (base := l.actualEntry) (off := 124) (by decide) ((frame p) + sign_extend (m := 64) (16 : BitVec 12))
    have eq : (frame p) + sign_extend (m := 64) (16 : BitVec 12) = nestedOffset p := by rfl
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps w38_2 (by decide) (by decide) (by decide),
      regStep_keeps w38_10 (by decide) (by decide) (by decide),
      result⟩

  obtain ⟨run42,calleePC,fr⟩ := one_call e pc40 (callTarget e)
  have obs : observe (address l.actualEntry 126) 126 s40 = event p 126 := by
    unfold event; rw [show p.entry = _ from buffer_entry e]; rfl
  rw [obs] at run42
  let u := callStep l.actualEntry a.callee.actualEntry s40
  let mid := m
  have finalMem : bytes a u = written mid (slot p 16) (BitVec.ofNat 64 off) :=
    (bytes_mem_congr (s := u) (t := s40) rfl).trans m40
  have stackFrame : MemoryFrame (p.stackWrite .linuxRV).Contains mid (bytes a u) := by
    rw [finalMem]
    exact MemoryFrame.store _ _ _ (r := p.stackWrite .linuxRV) (stackFit g (d := 16) (by decide)).1
  have k : Control a u := by
    refine ⟨fr,?_,ctl.memory.trans (stackFrame.weaken (fun _ h => Or.inr h)),?_⟩
    · change u.regs.get? .x2 = some (frame p)
      unfold u callStep stage
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact w40_2
    · rw [finalMem]
      exact ctl.saved.loan g _
  refine ⟨u,Segment.straight (rawPath e (steps_append run38 (steps_append run40 run42))) safe,
    ⟨calleePC,?_,k,?_,?_,?_⟩,?_⟩
  · rw [(actual_release e).2.2]
    unfold u callStep
    rw [read_put_other _ _ _ _ (by decide),read_put]; rfl
  · unfold u callStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w40_10
  · unfold u callStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w40_11
  · rw [finalMem]
    have word := congrArg BitVec.toNat (wordWritten mid (slot p 16) (BitVec.ofNat 64 off))
    rw [wordAt,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (by exact StreamDrop.readLE_bound _ _ 8)] at word
    exact word
  · exact View.trans (stackFrame.state g) view

end Quic.StreamAdvance.RISCV64
