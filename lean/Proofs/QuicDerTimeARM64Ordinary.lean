import Proofs.QuicDerTimeARM64DayLimit

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {n : Nat}

def ordinaryLog (b : Buffers) : List Event :=
  [⟨b.entry + 264,4,[]⟩,
   ⟨b.entry + 268,4,[]⟩,
   ⟨b.entry + 272,4,[]⟩,
   ⟨b.entry + 276,4,[]⟩]

theorem ordinaryDays (e : Loaded load a) (c : DateReg a s n 264)
    (valid : ¬ 11 < (value a.input n 1 - 1#64).toNat)
    (ne : value a.input n 1 ≠ 2#64) :
    ∃ t, Runs a (ordinaryLog a.b) s t ∧ Limited a t n 312 := by
  obtain ⟨lo,hi⟩ := inMonth _ valid
  have eq := ordinary (yearWord a.input n).toNat (value a.input n 1) lo hi ne
  have h := c.fields.live
  have p := h.atPC
  let u67 := opca550ea9 s
  have r66 := site66 e p
  have p67 : At a u67 268 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u68 := op92400129 u67
  have r67 := site67 e p67
  have p68 : At a u68 272 := by
    refine ⟨?_,p67.live,p67.frame⟩
    change u67.pc + 4 = _
    rw [p67.pc,BitVec.add_assoc]
    rfl
  let u69 := op91007929 u68
  have r68 := site68 e p68
  have p69 : At a u69 276 := by
    refine ⟨?_,p68.live,p68.frame⟩
    change u68.pc + 4 = _
    rw [p68.pc,BitVec.add_assoc]
    rfl
  have b := site69 e p69
  have path := r66.append (r67.append (r68.append (b)))
  refine ⟨_,path,⟨⟨⟨?_,p69.live,p69.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.fields.data⟩,c.year,c.month,c.day,?_⟩
  · change u69.pc + 36 = _
    rw [p69.pc,BitVec.add_assoc];rfl
  · rw [←c.month] at eq
    have m := congrArg (fun v : Address => BitVec.ofNat 64 (EthLib.Networking.Libp2p.Tls.monthDays
      (yearWord a.input n).toNat v.toNat)) c.month
    exact eq.trans m

theorem ordinaryScope (e : Loaded load a) :
    Scoped os.profile a.b (ordinaryLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 264) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 268) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 272) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 276) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.DerTime.ARM64
