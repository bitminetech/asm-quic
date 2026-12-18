import Proofs.QuicOnStreamWriteRISCV64Count

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem offset_scope (e : Loaded load a) : Scoped .linuxRV a.b (offsetLog a.b) := by
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 38) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (locator_cell e).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem flag_scope (e : Loaded load a) (nz : a.x.offset ≠ 0) :
    Scoped .linuxRV a.b (flagLog a.b a.x) := by
  have hit := (e.input.flag e.geometry nz).1
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 42) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 46) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 50) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem count_scope (e : Loaded load a) : Scoped .linuxRV a.b (countLog a.b) := by
  have hit := (e.input.count e.geometry).1
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def gateLog (b : Buffers) (x : Input) : List Event :=
  if x.offset = 0 then offsetLog b
  else if x.flags &&& 2064 ≠ 0 then offsetLog b ++ flagLog b x
  else (offsetLog b ++ flagLog b x) ++ countLog b

def gatePC (x : Input) := if x.Ignored then 216 else 72

structure Live (a : Invocation) (t : RAMMachine) : Prop where
  ptr : HasWord t 18 (streamPtr a.b a.x)
  count : HasWord t 22 (BitVec.ofNat 64 a.x.count)

theorem gate (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 38))
    (w : wordAt (bytes a s) (a.b.locator .linuxRV) = a.x.offset) :
    ∃ t, Runs a (gateLog a.b a.x) s t ∧ Scoped .linuxRV a.b (gateLog a.b a.x) ∧
      Control a (original a) t ∧ t.regs.get? .PC = some (address (buffers a).entry (gatePC a.x)) ∧
      wordAt (bytes a t) (a.b.locator .linuxRV) = a.x.offset ∧ (¬ a.x.Ignored → Live a t) := by
  obtain ⟨u,r,f,same,next,value⟩ := offset_test e c pc w
  have word : wordAt (bytes a u) (a.b.locator .linuxRV) = a.x.offset := by
    rw [bytes_mem_congr (a := a) (s := u) (t := s) same]; exact w
  unfold gateLog gatePC
  by_cases zero : a.x.offset = 0
  · have no : a.x.Ignored := Or.inl zero
    rw [if_pos zero,if_pos no]
    rw [if_pos zero] at next
    exact ⟨u,r,offset_scope e,f,next,word,fun h => False.elim (h no)⟩
  rw [if_neg zero]
  rw [if_neg zero] at next
  obtain ⟨v,more,ctl,ok,mid,ptr⟩ := flag_test e f next zero rfl value
  have stored : wordAt (bytes a v) (a.b.locator .linuxRV) = a.x.offset := by
    rw [bytes_mem_congr (a := a) (s := v) (t := u) ok]; exact word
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
  obtain ⟨t,path,out,mem,last,pointer,cnt⟩ := count_test e ctl mid ptr rfl
  refine ⟨t,first.append path,scope.append (count_scope e),out,?_,?_,
    fun _ => ⟨pointer,cnt⟩⟩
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
  · rw [bytes_mem_congr (a := a) (s := t) (t := v) mem]; exact stored

end Quic.OnStreamWrite.RISCV64
