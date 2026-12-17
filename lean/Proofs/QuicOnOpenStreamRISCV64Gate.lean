import Proofs.QuicOnOpenStreamRISCV64Branch

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem offset_scope (e : Loaded load a) : Scoped .linuxRV a.b (offsetLog a.b) := by
  have size : (a.b.code .linuxRV).size = 160 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (request_cell e).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 42) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem flag_scope (e : Loaded load a) (nz : a.x.offset ≠ 0) :
    Scoped .linuxRV a.b (flagLog a.b a.x) := by
  have hit := (e.input.flag e.geometry nz).1
  have size : (a.b.code .linuxRV).size = 160 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 54) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def gateLog (b : Buffers) (x : Input) : List Event :=
  if x.offset = 0 then offsetLog b else offsetLog b ++ flagLog b x

theorem gate_public {b : Buffers} {x y : Input} (h : Public x y) :
    gateLog b x = gateLog b y := by
  simp only [gateLog,flagLog,flagAt,h.offset]

def gatePC (x : Input) := if x.Active then 58 else 92

theorem gate (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 40))
    (w : wordAt (bytes a s) (a.b.request .linuxRV) = a.x.offset) :
    ∃ t, Runs a (gateLog a.b a.x) s t ∧ Scoped .linuxRV a.b (gateLog a.b a.x) ∧
      Control a (original a) t ∧ t.regs.get? .PC = some (address (buffers a).entry (gatePC a.x)) ∧
      wordAt (bytes a t) (a.b.request .linuxRV) = a.x.offset ∧
      (a.x.Active → HasWord t 9 (a.b.state + a.x.offset)) := by
  obtain ⟨u,r,f,same,next,value⟩ := offset_test e c pc w
  have word : wordAt (bytes a u) (a.b.request .linuxRV) = a.x.offset := by
    rw [bytes_mem_congr (a := a) (s := u) (t := s) same]; exact w
  unfold gateLog gatePC
  by_cases zero : a.x.offset = 0
  · have no : ¬ a.x.Active := fun h => h.1 zero
    rw [if_pos zero,if_neg no]
    rw [if_pos zero] at next
    exact ⟨u,r,offset_scope e,f,next,word,fun h => False.elim (no h)⟩
  rw [if_neg zero]
  rw [if_neg zero] at next
  obtain ⟨t,more,ctl,ok,final,nine⟩ := flag_test e f next zero rfl value
  refine ⟨t,r.append more,(offset_scope e).append (flag_scope e zero),ctl,?_,?_,fun _ => nine⟩
  · by_cases active : a.x.Active
    · rw [if_pos active]
      rw [if_neg (show ¬ stateFlag a.x ≠ 2 from fun ne => ne ((flag_ok zero).mpr active))] at final
      exact final
    · rw [if_neg active]
      rw [if_pos (mt (flag_ok zero).mp active)] at final
      exact final
  · rw [bytes_mem_congr (a := a) (s := t) (t := u) ok]; exact word

end Quic.OnOpenStream.RISCV64
