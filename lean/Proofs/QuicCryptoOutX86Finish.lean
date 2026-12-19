import Proofs.QuicCryptoOutX86Return
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem exitScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  refine Scoped.cons (g.observed (d := 245) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 249) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.sp - 32, 8) from .inr (.inr (.inr (Geometry.inStack (pushStore e 32 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 251) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.sp - 24, 8) from .inr (.inr (.inr (Geometry.inStack (pushStore e 24 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 253) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.sp - 16, 8) from .inr (.inr (.inr (Geometry.inStack (pushStore e 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 254) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.sp - 8, 8) from .inr (.inr (.inr (Geometry.inStack (pushStore e 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 255) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.sp, 8) from .inr (.inr (.inr (return_slot e)))))) ?_
  exact Scoped.empty

theorem Base.epilogue {pc : Nat} {m : Bytes} (c : Base a s pc)
    (out : Mirror a.b.extent (view (bytes s.mem) a.b.state) m) : Epilogue a m s :=
  ⟨c.here.frame,out,c.bank,c.here.live,c.ambient,c.r14,c.r15,c.sp⟩

def rejectLog (p : Buffers) : List Event :=
  [⟨p.entry + 240, 5, []⟩]

theorem rejectScope (e : Loaded load a) :
    Scoped os.profile a.b (rejectLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  refine Scoped.cons (g.observed (d := 240) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem rejectExit (e : Loaded load a) {m : Bytes} (c : Base a s 240)
    (out : Mirror a.b.extent (view (bytes s.mem) a.b.state) m) :
    ∃ z, Runs a (rejectLog a.b ++ exitLog a.b) s z ∧ Done 1 a m z := by
  have p := c.here
  let u61 := opb801000000 s
  have r60 := site60 e p
  have p61 : At a u61 245 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r60
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have eq := p61.pc
  have done : Epilogue a m u61 :=
    ⟨p61.frame,out,c.bank,p61.live,c.ambient,c.r14,c.r15,c.sp⟩
  have value : u61.regs.rax = 1 := rfl
  obtain ⟨z,last,result,_⟩ := restore_exit e done eq value
  exact ⟨z,run.append last,result⟩

def exhaustedLog (p : Buffers) : List Event :=
  [⟨p.entry + 233, 5, []⟩,
   ⟨p.entry + 238, 2, []⟩]

theorem exhaustedScope (e : Loaded load a) :
    Scoped os.profile a.b (exhaustedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  refine Scoped.cons (g.observed (d := 233) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 238) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exhaustedExit (e : Loaded load a) {m : Bytes} (c : Base a s 233)
    (out : Mirror a.b.extent (view (bytes s.mem) a.b.state) m) :
    ∃ z, Runs a (exhaustedLog a.b ++ exitLog a.b) s z ∧ Done 2 a m z := by
  have p := c.here
  let u59 := opb802000000 s
  have r58 := site58 e p
  have p59 : At a u59 238 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r58
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have eq : u59.rip+2+5 = a.b.entry + BitVec.ofNat 64 245 := by
    rw [p59.pc];unfold buffers;bv_omega
  have r := site59 e p59 (by rw [eq];exact canonicalSite e 245 (by decide))
  simp only [observe,p59.pc] at r
  let v := opeb05 u59
  have done : Epilogue a m v :=
    ⟨p59.frame,out,c.bank,p59.live,c.ambient,c.r14,c.r15,c.sp⟩
  have value : v.regs.rax = 2 := rfl
  obtain ⟨z,last,result,_⟩ := restore_exit e done eq value
  exact ⟨z,(run.append r).append last,result⟩

def sentLog (p : Buffers) : List Event :=
  [⟨p.entry + 229, 2, []⟩,
   ⟨p.entry + 231, 2, []⟩]

theorem sentScope (e : Loaded load a) :
    Scoped os.profile a.b (sentLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  refine Scoped.cons (g.observed (d := 229) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 231) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem sentExit (e : Loaded load a) {m : Bytes} (c : Base a s 229)
    (out : Mirror a.b.extent (view (bytes s.mem) a.b.state) m) :
    ∃ z, Runs a (sentLog a.b ++ exitLog a.b) s z ∧ Done 0 a m z := by
  have p := c.here
  let u57 := op31c0 s
  have r56 := site56 e p
  have p57 : At a u57 231 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 2 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r56
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have eq : u57.rip+2+12 = a.b.entry + BitVec.ofNat 64 245 := by
    rw [p57.pc];unfold buffers;bv_omega
  have r := site57 e p57 (by rw [eq];exact canonicalSite e 245 (by decide))
  simp only [observe,p57.pc] at r
  let v := opeb0c u57
  have done : Epilogue a m v :=
    ⟨p57.frame,out,c.bank,p57.live,c.ambient,c.r14,c.r15,c.sp⟩
  have value : v.regs.rax = 0 := rfl
  obtain ⟨z,last,result,_⟩ := restore_exit e done eq value
  exact ⟨z,(run.append r).append last,result⟩

theorem rollbackExit (e : Loaded load a) (c : Active a s 240)
    (fail : a.x.answer = ⟨1,a.x.arena⟩) :
    ∃ z, Runs a (rejectLog a.b ++ exitLog a.b) s z ∧
      Done (BitVec.ofNat 64 a.x.answer.status) a a.x.answer.state z := by
  rw [fail]
  exact rejectExit e c.toBase (c.view.inputs e.geometry e.input).1

end Quic.CryptoOut.X86_64
