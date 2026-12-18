import Proofs.QuicSegmentAddARM64Write


namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


structure Final (a : Invocation os) (t : State) : Prop where
  done : Done 0 a (bytes t.mem) t
  state : Mirror a.b.extent (view (bytes t.mem) a.b.state) a.x.output.arena
  result : ∀ i < 8, view (bytes t.mem) a.b.outcome i =
    (EthLib.Base.ByteOrder.toLE 8 a.x.output.error).getD i 0

theorem conclude (e : Loaded load a) {m : Bytes} {err : Nat}
    (h : Live a s 260) (word : reg s 9 = BitVec.ofNat 64 err)
    (ok : err < 2^64) (cur : Mirror a.b.extent (view (bytes s.mem) a.b.state) m)
    (eq : a.x.output = ⟨m,err⟩) :
    ∃ t, Runs a (writeLog a.b ++ exitLog a.b) s t ∧ Final a t := by
  obtain ⟨t,path,done,same⟩ := writeResult e h word
  refine ⟨t,path,?_,?_,?_⟩
  · rw [same];exact done
  · rw [same,eq];exact resultState e.geometry cur _
  · rw [same,eq];exact resultBytes _ _ ok

def successLog (b : Buffers) : List Event :=
  [⟨b.entry + 256,4,[]⟩]

theorem successScope (e : Loaded load a) :
    Scoped os.profile a.b (successLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 256) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem success (e : Loaded load a) {m : Bytes} (h : Live a s 256)
    (cur : Mirror a.b.extent (view (bytes s.mem) a.b.state) m)
    (eq : a.x.output = ⟨m,0⟩) :
    ∃ t, Runs a (successLog a.b ++ (writeLog a.b ++ exitLog a.b)) s t ∧ Final a t := by
  have p := h.atPC
  let u65 := opd2800009 s
  have r64 := site64 e p
  have p65 : At a u65 260 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let v := u65
  have run := r64
  have path : Runs a (successLog a.b) s v := run
  have live : Live a v 260 := ⟨p65,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  have val : reg v 9 = BitVec.ofNat 64 0 := rfl
  obtain ⟨t,exit,done⟩ := conclude e live val (by decide) cur eq
  exact ⟨t,path.append exit,done⟩

def failureLog (b : Buffers) : List Event :=
  [⟨b.entry + 248,4,[]⟩,
   ⟨b.entry + 252,4,[]⟩]

theorem failureScope (e : Loaded load a) :
    Scoped os.profile a.b (failureLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 248) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 252) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem failure (e : Loaded load a) {m : Bytes} (h : Live a s 248)
    (cur : Mirror a.b.extent (view (bytes s.mem) a.b.state) m)
    (eq : a.x.output = ⟨m,1⟩) :
    ∃ t, Runs a (failureLog a.b ++ (writeLog a.b ++ exitLog a.b)) s t ∧ Final a t := by
  have p := h.atPC
  let u63 := opd2800029 s
  have r62 := site62 e p
  have p63 : At a u63 252 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have r63 := site63 e p63
  let v := op14000002 u63
  have dest : v.pc = a.b.entry + BitVec.ofNat 64 260 := by
    change u63.pc + 8 = _
    rw [p63.pc]
    unfold buffers
    bv_omega
  have run := r62.append r63
  have destPC : At a v 260 := ⟨dest,h.atPC.live,h.atPC.frame⟩
  have path : Runs a (failureLog a.b) s v := run
  have live : Live a v 260 := ⟨destPC,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  have val : reg v 9 = BitVec.ofNat 64 1 := rfl
  obtain ⟨t,exit,done⟩ := conclude e live val (by decide) cur eq
  exact ⟨t,path.append exit,done⟩


end Quic.SegmentAdd.ARM64
