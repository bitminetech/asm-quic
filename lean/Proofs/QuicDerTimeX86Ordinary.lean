import Proofs.QuicDerTimeX86DayLimit

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {n : Nat}

def ordinaryLog (b : Buffers) : List Event :=
  [⟨b.entry + 253,3,[]⟩,
   ⟨b.entry + 256,4,[]⟩,
   ⟨b.entry + 260,3,[]⟩,
   ⟨b.entry + 263,3,[]⟩,
   ⟨b.entry + 266,3,[]⟩,
   ⟨b.entry + 269,2,[]⟩]

theorem ordinaryDays (e : Loaded load a) (c : DateReg a s n 253)
    (valid : ¬ 11 < (value a.input n 1 - 1#64).toNat)
    (ne : value a.input n 1 ≠ 2#64) :
    ∃ t, Runs a (ordinaryLog a.b) s t ∧ Limited a t n 305 := by
  obtain ⟨lo,hi⟩ := inMonth _ valid
  have eq := ordinary (yearWord a.input n).toNat (value a.input n 1) lo hi ne
  have h := c.fields.live
  have p := h.atPC
  let u65 := op4c89e0 s
  have r64 := site64 e p
  have p65 : At a u65 256 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u66 := op48c1e803 u65
  have r65 := site65 e p65
  have p66 : At a u66 260 := by
    refine ⟨?_,p65.live,p65.frame⟩
    change u65.rip + 4 = _
    rw [p65.pc,BitVec.add_assoc]
    rfl
  let u67 := op4c31e0 u66
  have r66 := site66 e p66
  have p67 : At a u67 263 := by
    refine ⟨?_,p66.live,p66.frame⟩
    change u66.rip + 3 = _
    rw [p66.pc,BitVec.add_assoc]
    rfl
  let u68 := op83e001 u67
  have r67 := site67 e p67
  have p68 : At a u68 266 := by
    refine ⟨?_,p67.live,p67.frame⟩
    change u67.rip + 3 = _
    rw [p67.pc,BitVec.add_assoc]
    rfl
  let u69 := op83c01e u68
  have r68 := site68 e p68
  have p69 : At a u69 269 := by
    refine ⟨?_,p68.live,p68.frame⟩
    change u68.rip + 3 = _
    rw [p68.pc,BitVec.add_assoc]
    rfl
  have b := site69 e p69 (by
    rw [p69.pc,BitVec.add_assoc,BitVec.add_assoc]
    exact canonicalSite e 305 (by decide))
  have path := r64.append (r65.append (r66.append (r67.append (r68.append (b)))))
  simp only [observe,p.pc,p65.pc,p66.pc,p67.pc,p68.pc,p69.pc,List.cons_append,List.nil_append] at path
  refine ⟨_,path,⟨⟨⟨?_,p69.live,p69.frame⟩,h.stack,h.bank,h.ambient⟩,c.fields.data⟩,c.year,c.month,c.day,?_⟩
  · change u69.rip + 2 + 34 = _
    rw [p69.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · rw [←c.month] at eq
    have m := congrArg (fun v : Address => BitVec.ofNat 64 (EthLib.Networking.Libp2p.Tls.monthDays
      (yearWord a.input n).toNat v.toNat)) c.month
    exact eq.trans m

theorem ordinaryScope (e : Loaded load a) :
    Scoped os.profile a.b (ordinaryLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 253) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 256) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 260) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 263) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 266) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 269) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.X86_64
