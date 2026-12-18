import Proofs.QuicOnStreamWriteX86Count

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem offset_scope (e : Loaded load a) : Scoped os.profile a.b (offsetLog a.b) := by
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 34) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (locator_cell e).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 39) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 42) (w := 6) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem flag_scope (e : Loaded load a) (nz : a.x.offset ≠ 0) :
    Scoped os.profile a.b (flagLog a.b a.x) := by
  have hit := (e.input.flag e.geometry nz).1
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 53) (w := 8) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 61) (w := 6) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem count_scope (e : Loaded load a) : Scoped os.profile a.b (countLog a.b) := by
  have hit := (e.input.count e.geometry).1
  have cell : Cell os.profile (buffers a) (frameBase (buffers a)) :=
    e.geometry.cell (d := 0) (by rw [frame_eq _ os,BitVec.add_zero])
      (by cases os <;> decide) (by decide)
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 67) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell.read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 71) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 75) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 78) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 81) (w := 6) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def gateLog (b : Buffers) (x : Input) : List Event :=
  if x.offset = 0 then offsetLog b
  else if x.flags &&& 2064 ≠ 0 then offsetLog b ++ flagLog b x
  else (offsetLog b ++ flagLog b x) ++ countLog b

def gatePC (x : Input) := if x.Ignored then 277 else 87

structure Live (a : Invocation os) (t : Cpu) : Prop where
  ptr : t.regs.rbp = streamPtr a.b a.x
  count : t.regs.rbx = BitVec.ofNat 64 a.x.count
  arg : t.regs.rax = BitVec.ofNat 64 a.x.count

theorem gate (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 34)
    (w : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset) :
    ∃ t, Runs a (gateLog a.b a.x) s t ∧ Scoped os.profile a.b (gateLog a.b a.x) ∧
      Control a (original a) t ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 (gatePC a.x) ∧
      wordAt (bytes t.mem) (a.b.locator os.profile) = a.x.offset ∧ (¬ a.x.Ignored → Live a t) := by
  obtain ⟨u,r,f,same,next,value⟩ := offset_test e c pc w
  have word : wordAt (bytes u.mem) (a.b.locator os.profile) = a.x.offset := by
    rw [same]; exact w
  unfold gateLog gatePC
  by_cases zero : a.x.offset = 0
  · have no : a.x.Ignored := Or.inl zero
    rw [if_pos zero,if_pos no]
    rw [if_pos zero] at next
    exact ⟨u,r,offset_scope e,f,next,word,fun h => False.elim (h no)⟩
  rw [if_neg zero]
  rw [if_neg zero] at next
  obtain ⟨v,more,ctl,ok,mid,ptr⟩ := flag_test e f next zero rfl value
  have stored : wordAt (bytes v.mem) (a.b.locator os.profile) = a.x.offset := by
    rw [ok]; exact word
  have first := r.append more
  have scope := (offset_scope e).append (flag_scope e zero)
  by_cases stop : a.x.flags &&& 2064 ≠ 0
  · have no : a.x.Ignored := by
      rcases (mask _).mp stop with fin|reset
      · exact .inr (.inl fin)
      · exact .inr (.inr (.inl reset))
    rw [if_pos stop,if_pos no]
    rw [if_pos stop] at mid
    exact ⟨v,first,scope,ctl,mid,stored,fun h => False.elim (h no)⟩
  rw [if_neg stop]
  rw [if_neg stop] at mid
  obtain ⟨t,path,out,mem,last,pointer,cnt,arg⟩ := count_test e ctl mid ptr rfl
  refine ⟨t,first.append path,scope.append (count_scope e),out,?_,?_,
    fun _ => ⟨pointer,cnt,arg⟩⟩
  · have iff : BitVec.ofNat 64 a.x.count = 0 ↔ a.x.Ignored := by
      have z : BitVec.ofNat 64 a.x.count = 0 ↔ a.x.count = 0 := by
        constructor
        · intro eq
          rw [← e.input.count_nat,eq]
          rfl
        · intro eq; rw [eq]; rfl
      rw [z,Input.Ignored]
      have keep := mt (mask _).mpr stop
      exact ⟨fun h => .inr (.inr (.inr h)),fun h => h.elim (fun i => (zero i).elim)
        (fun h => h.elim (fun i => (keep (.inl i)).elim)
          (fun h => h.elim (fun i => (keep (.inr i)).elim) id))⟩
    simp only [iff] at last
    exact last
  · rw [mem]; exact stored

end Quic.OnStreamWrite.X86_64
