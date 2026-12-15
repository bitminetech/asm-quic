import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64Args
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

def packTrace (p : Buffers) (k : Nat) : List Event :=
  [event p 56 [(.write,slot p 16,8)],
   event p 58 [(.write,slot p 24,8)],
   event p 60]

theorem packTraceSafe (g : Geometry .linuxRV p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ packTrace p k, localEvent .linuxRV p ev := by
  intro ev mem
  simp only [packTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 56 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (stackRoom g 16 8 (by decide) (by decide))
  · apply siteBound g 58 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (stackRoom g 24 8 (by decide) (by decide))
  · apply siteBound g 60 (by decide)
    simp

theorem pack (e : Loaded l a) (ctl : Control a s) (pc : Located a s 56)
    (scratch : Scratch s) (arg : HasWord s 10 (listAddress a)) (cap : HasWord s 11 6) :
    ∃ t, Segment a d (packTrace (buffers a) (streamKey a)) s t ∧
      Located a t 62 ∧ Control a t ∧ Scratch t ∧ bytes a t = request (buffers a) (bytes a s) ∧
      HasWord t 10 (listAddress a) ∧ HasWord t 11 (slot (buffers a) 16) := by
  let p := buffers a
  let m := bytes a s
  have g := e.geometry
  have scope56 := (stackScope e 16 (by decide) (by decide)).2
  have op56 := one_store8 (base := 2) (src := 0) e (locate e ctl pc) (by decide) (by decide) (by decide)
    (frame p) 0 (slot p 16) ctl.sp (by rfl)
    16 (by rfl) (by rfl) scope56 scope56.2.1
  have obs56 : observe (address l.actualEntry 56) 56 s = event p 56 [(.write,slot p 16,8)] := by
    unfold event;rw [show p.entry = _ from buffer_entry e]
    have word : s.regs.get? .x2 = some (frame p) := ctl.sp
    simp only [observe,reg,word,Option.getD_some];try rfl
  obtain ⟨r56,pc58⟩ := op56
  rw [obs56] at r56
  let u := storeStep l.actualEntry 56 s (a.physical (slot p 16)) 8 ((0 : Address).setWidth (8*8))
  have mem56 := storeBytes (s := s) e (stackFit g (d := 16) (by decide)).2.2 scope56 56 0 rfl
  have sp58 : HasWord u 2 (frame p) := store_keeps ctl.sp (by decide) (by decide)
  have arg58 : HasWord u 10 (listAddress a) := store_keeps arg (by decide) (by decide)
  have scope58 := (stackScope e 24 (by decide) (by decide)).2
  have op58 := one_store8 (base := 2) (src := 11) e (show At (a := a) l u 58 from pc58) (by decide) (by decide) (by decide)
    (frame p) 6 (slot p 24) sp58 (store_keeps cap (by decide) (by decide))
    24 (by rfl) (by rfl) scope58 scope58.2.1
  have obs58 : observe (address l.actualEntry 58) 58 u = event p 58 [(.write,slot p 24,8)] := by
    unfold event;rw [show p.entry = _ from buffer_entry e]
    have word : u.regs.get? .x2 = some (frame p) := sp58
    simp only [observe,reg,word,Option.getD_some];try rfl
  obtain ⟨r58,pc60⟩ := op58
  rw [obs58] at r58
  let v := storeStep l.actualEntry 58 u (a.physical (slot p 24)) 8 ((6 : Address).setWidth (8*8))
  have mem58 := storeBytes (s := u) e (stackFit g (d := 24) (by decide)).2.2 scope58 58 6 mem56
  have sp60 : HasWord v 2 (frame p) := store_keeps sp58 (by decide) (by decide)
  have arg60 : HasWord v 10 (listAddress a) := store_keeps arg58 (by decide) (by decide)
  have step := one_addi (src := 2) (dst := 11) e (show At (a := a) l v 60 from pc60)
    (by decide) (by decide) (by decide) (frame p) sp60 16 (by rfl)
  have obs60 : observe (address l.actualEntry 60) 60 v = event p 60 := by
    unfold event;rw [show p.entry = _ from buffer_entry e];rfl
  rw [obs60] at step
  let t := regStep l.actualEntry 60 v 11 (slot p 16)
  have endAt : At (a := a) l t 62 := step.2
  have mem : bytes a t = request p m := (bytes_mem_congr (s := t) (t := v) rfl).trans mem58
  have run := steps_append r56 (steps_append r58 step.1)
  refine ⟨t,Segment.straight (rawPath e run) (packTraceSafe g (tableFit a)),locateAt e endAt,
    ⟨endAt.frame,regStep_keeps sp60 (by decide) (by decide) (by decide),?_,?_⟩,
    scratch.storeStep.storeStep.regStep,mem,regStep_keeps arg60 (by decide) (by decide) (by decide),
    word_set (by decide) _⟩
  · rw [mem];exact ctl.memory.trans ((requestFrame g m).weaken fun _ h => Or.inr h)
  · rw [mem];exact requestSaved e ctl

theorem prepare (e : Loaded l a) (ctl : Control a s) (pc : Located a s 50)
    (scratch : Scratch s) (base : HasWord s 5 (streamPtr a)) :
    let p := buffers a
    ∃ t, Segment a d (argTrace p (streamKey a) ++ packTrace p (streamKey a)) s t ∧
      Located a t 62 ∧ Control a t ∧ Scratch t ∧ bytes a t = request p (bytes a s) ∧
      HasWord t 10 (listAddress a) ∧ HasWord t 11 (slot p 16) := by
  obtain ⟨u,s1,pu,cu,su,mu,arg,cap⟩ := prepareRegs (d := d) e ctl pc scratch base
  obtain ⟨t,s2,pt,ct,st,mt,ready⟩ := pack (d := d) e cu pu su arg cap
  rw [mu] at mt
  exact ⟨t,s1.append s2,pt,ct,st,mt,ready⟩

end Quic.StreamAdvance.RISCV64
