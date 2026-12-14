import Proofs.QuicStateSizeX86Steps
import Proofs.QuicCloseTimerX86_64Prefix

namespace Quic.StateSize.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Layout.Registered (Observation)
open Quic.Layout.X86_64 (OS byteAt nonvolatile ambient)
open Quic.StateSize.Registered hiding Operand
open Quic.StreamDropRx.Registered (readsImage)
open Quic.HeapFree.X86_64 (addr)
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)
open Quic.StreamDropRx.X86_64 (MemoryFrame address_inside)
open Quic.HeapAlloc.Registered (offset_nat)
variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.CloseTimer.X86_64 (read_write_word)

def scratch (s : Cpu) : Region := ⟨work s,144⟩
def stack (s : Cpu) : Region := ⟨work s,152⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.rsi,8⟩
def allowed (s : Cpu) (v : Address) := (scratch s).Contains v ∨ (outputRegion s).Contains v

theorem inside {r : Region} (valid : r.Valid) {d : Nat} (fit : d < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 d) := address_inside r.base valid fit

theorem locations (e : Entry os l a) :
    a.child.actualEntry = l.actualEntry+47-415 ∧ a.child.actualCall = l.actualEntry+42 := by
  rw [a.child.entryIdentity,a.child.callIdentity,l.entryIdentity,e.dispatch.layout,
    e.dispatch.nested,e.dispatch.slide,e.dispatch.symbol]
  cases os <;> simp only [Quic.Layout.Registered.linkedEntry,OS.profile,childSite,dispatch] <;> bv_omega

theorem stackEq (l : Load os.profile) (a : Invocation os) :
    (buffers l a).stack os.profile = stack a.cpu ∧
    (buffers l a).scratch os.profile = scratch a.cpu := by cases os <;> exact ⟨rfl,rfl⟩

theorem stackValid (e : Entry os l a) : (stack a.cpu).Valid :=
  (stackEq l a).1 ▸ e.geometry.stackValid

theorem scratchIn {s : Cpu} {v} (h : (scratch s).Contains v) : (stack s).Contains v :=
  ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (by decide : 144 ≤ 152) _)⟩

theorem scratchValid (e : Entry os l a) : (scratch a.cpu).Valid :=
  Nat.le_trans (Nat.add_le_add_left (by decide : 144 ≤ 152) _) (stackValid e)

theorem frameApart (e : Entry os l a) {r : Region}
    (mem : r ∈ [(buffers l a).input,(buffers l a).output,
      (buffers l a).code os.profile,(buffers l a).child os.profile]) :
    (stack a.cpu).Disjoint r := by
  rw [← (stackEq l a).1]
  exact e.geometry.stackApart _ mem

theorem wrapper (e : Entry os l a) : (buffers l a).code os.profile = ⟨l.actualEntry,75⟩ := by
  cases os <;> rfl

theorem embedded (e : Entry os l a) : (buffers l a).child os.profile =
    ⟨a.child.actualEntry,Quic.Layout.Registered.x86Image.length⟩ := by cases os <;> rfl

theorem textAt (e : Entry os l a) {i : Nat} (hi : i < 75) :
    ((buffers l a).code os.profile).Contains (addr l.actualEntry i) := by
  have valid := e.geometry.codeValid
  rw [wrapper e] at valid ⊢
  exact inside valid hi

theorem stepAt (e : Entry os l a) (j : Nat) (h : j ∈ x86Sites) :
    canonical (addr l.actualEntry j) = true := by
  have lim : ∀ i ∈ x86Sites, i < 75 := by decide +kernel
  exact e.canonical ((buffers l a).code os.profile) (by simp) _ (textAt e (lim j h))

theorem callAt (e : Entry os l a) : canonical (l.actualEntry + 47 - 415) = true := by
  rw [← (locations e).1]
  apply e.canonical ((buffers l a).child os.profile) (by simp)
  rw [embedded e]
  exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < Quic.Layout.Registered.x86Image.length; decide +kernel)⟩

theorem backAt (e : Entry os l a) : canonical (resume l) = true := by
  apply e.canonical (callerRegion l) (by simp)
  have h := e.dispatch.callValid
  have eq : resume l = (callerRegion l).base + BitVec.ofNat 64
      ((dispatch os.profile).setup.length + (dispatch os.profile).instruction.length) := by
    simp only [resume,callerRegion,BitVec.ofNat_add]
    bv_omega
  rw [eq]
  exact inside h (by simp only [callerRegion,List.length_append]; cases os <;> decide +kernel)

theorem activeImage (e : Entry os l a) {m} (f : MemoryFrame (allowed a.cpu) a.cpu.mem m) :
    readsImage m.read l.actualEntry x86Image := by
  refine f.image e.image ?_
  intro i hi h
  exact h.elim (fun hs => frameApart e (r := (buffers l a).code os.profile) (by simp) _
    (scratchIn hs) (textAt e hi)) (fun ho => e.geometry.resultApart _
      (by exact List.mem_cons_of_mem _ List.mem_cons_self) _ ho (textAt e hi))

theorem stored {s : Cpu} (ok : (scratch s).Valid) {m : Mem} (f : MemoryFrame (scratch s).Contains s.mem m)
    (d : Nat) (hd : d+8 ≤ 144) (w : Val) :
    MemoryFrame (scratch s).Contains s.mem (m.writeSize .q (addr (work s) d) w) := by
  refine f.trans (.word _ _ _ ?_)
  intro i hi
  rw [addr,BitVec.add_assoc,← BitVec.ofNat_add]
  exact inside ok (by change d+i < 144; omega)

theorem separate (m : Mem) (p : Address) (i j : Nat) (w : Val)
    (il : i ≤ 144) (jl : j ≤ 144) (apart : i+8 ≤ j ∨ j+8 ≤ i) :
    (m.writeSize .q (addr p i) w).readSize .q (addr p j) = m.readSize .q (addr p j) := by
  let cells := fun a => ∃ k < 8, a = addr p i + BitVec.ofNat 64 k
  have f : MemoryFrame cells m (m.writeSize .q (addr p i) w) :=
    .word _ _ _ (fun k hk => ⟨k,hk,rfl⟩)
  apply f.read64
  rintro d hd ⟨k,hk,eq⟩
  simp only [addr,BitVec.add_assoc,← BitVec.ofNat_add] at eq
  have nat := congrArg (fun a : Address => (a-p).toNat) eq
  simp only [BitVec.add_comm p,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at nat
  omega

end Quic.StateSize.X86_64
