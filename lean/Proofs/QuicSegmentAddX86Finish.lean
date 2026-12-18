import Proofs.QuicSegmentAddX86Write
import Proofs.QuicSegmentAddX86Compare


namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


structure Final (a : Invocation os) (t : Cpu) : Prop where
  done : Done 0 a (bytes t.mem) t
  state : Mirror a.b.extent (view (bytes t.mem) a.b.state) a.x.output.arena
  result : ∀ i < 8, view (bytes t.mem) a.b.outcome i =
    (EthLib.Base.ByteOrder.toLE 8 a.x.output.error).getD i 0

theorem conclude (e : Loaded load a) {m : Bytes} {err : Nat}
    (h : Live a s 256) (word : s.regs.rax = BitVec.ofNat 64 err)
    (ok : err < 2^64) (cur : Mirror a.b.extent (view (bytes s.mem) a.b.state) m)
    (eq : a.x.output = ⟨m,err⟩) :
    ∃ t, Runs a (writeLog a.b ++ exitLog a.b) s t ∧ Final a t := by
  obtain ⟨t,path,done,same⟩ := writeResult e h word
  refine ⟨t,path,?_,?_,?_⟩
  · rw [same];exact done
  · rw [same,eq];exact resultState e.geometry cur _
  · rw [same,eq];exact resultBytes _ _ ok

def successLog (b : Buffers) : List Event :=
  [⟨b.entry + 254,2,[]⟩]

theorem successScope (e : Loaded load a) :
    Scoped os.profile a.b (successLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 254) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem success (e : Loaded load a) {m : Bytes} (h : Live a s 254)
    (cur : Mirror a.b.extent (view (bytes s.mem) a.b.state) m)
    (eq : a.x.output = ⟨m,0⟩) :
    ∃ t, Runs a (successLog a.b ++ (writeLog a.b ++ exitLog a.b)) s t ∧ Final a t := by
  have p := h.atPC
  let u73 := op31c0 s
  have r72 := site72 e p
  have p73 : At a u73 256 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 2 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let v := u73
  have run := r72
  simp only [observe,p.pc] at run
  have path : Runs a (successLog a.b) s v := run
  have live : Live a v 256 := ⟨p73,h.stack,h.bank,h.ambient,h.out⟩
  have val : v.regs.rax = BitVec.ofNat 64 0 := rfl
  obtain ⟨t,exit,done⟩ := conclude e live val (by decide) cur eq
  exact ⟨t,path.append exit,done⟩

def failureLog (b : Buffers) : List Event :=
  [⟨b.entry + 247,5,[]⟩,
   ⟨b.entry + 252,2,[]⟩]

theorem failureScope (e : Loaded load a) :
    Scoped os.profile a.b (failureLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 247) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 252) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem failure (e : Loaded load a) {m : Bytes} (h : Live a s 247)
    (cur : Mirror a.b.extent (view (bytes s.mem) a.b.state) m)
    (eq : a.x.output = ⟨m,1⟩) :
    ∃ t, Runs a (failureLog a.b ++ (writeLog a.b ++ exitLog a.b)) s t ∧ Final a t := by
  have p := h.atPC
  let u71 := opb801000000 s
  have r70 := site70 e p
  have p71 : At a u71 252 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have dest : u71.rip + 2 + 2 = a.b.entry + BitVec.ofNat 64 256 := by
    rw [p71.pc]
    unfold buffers
    bv_omega
  have r71 := site71 e p71 (by rw [dest];exact canonicalSite e 256 (by decide))
  let v := opeb02 u71
  have run := r70.append r71
  simp only [observe,p.pc,p71.pc,List.cons_append,List.nil_append] at run
  have destPC : At a v 256 := ⟨dest,h.atPC.live,h.atPC.frame⟩
  have path : Runs a (failureLog a.b) s v := run
  have live : Live a v 256 := ⟨destPC,h.stack,h.bank,h.ambient,h.out⟩
  have val : v.regs.rax = BitVec.ofNat 64 1 := rfl
  obtain ⟨t,exit,done⟩ := conclude e live val (by decide) cur eq
  exact ⟨t,path.append exit,done⟩


end Quic.SegmentAdd.X86_64
