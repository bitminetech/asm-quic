import Proofs.QuicCryptoOutARM64Return
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem exitScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (g.observed (d := 248) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 48, 16) from .inr (.inr (.inr (Geometry.inStack (frameStore e 48 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 252) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 32, 16) from .inr (.inr (.inr (Geometry.inStack (frameStore e 32 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 256) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 16, 16) from .inr (.inr (.inr (Geometry.inStack (frameStore e 16 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 260) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 0, 16) from .inr (.inr (.inr (Geometry.inStack (frameStore e 0 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 264) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem Base.epilogue {pc : Nat} {m : Bytes} (c : Base a s pc)
    (out : Mirror a.b.extent (view (bytes s.mem) a.b.state) m) : Epilogue a m s :=
  ⟨c.here.frame,out,c.bank,c.here.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩

def rejectLog (p : Buffers) : List Event :=
  [⟨p.entry + 244, 4, []⟩]

theorem rejectScope (e : Loaded load a) :
    Scoped os.profile a.b (rejectLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (g.observed (d := 244) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem rejectExit (e : Loaded load a) {m : Bytes} (c : Base a s 244)
    (out : Mirror a.b.extent (view (bytes s.mem) a.b.state) m) :
    ∃ z, Runs a (rejectLog a.b ++ exitLog a.b) s z ∧ Done 1 a m z := by
  have p := c.here
  let u62 := opd2800020 s
  have r61 := site61 e p
  have p62 : At a u62 248 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r61
  have eq := p62.pc
  have done : Epilogue a m u62 :=
    ⟨p62.frame,out,c.bank,p62.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  have value : reg u62 0 = 1 := rfl
  obtain ⟨z,last,result,_⟩ := restore_exit e done eq value
  exact ⟨z,run.append last,result⟩

def exhaustedLog (p : Buffers) : List Event :=
  [⟨p.entry + 236, 4, []⟩,
   ⟨p.entry + 240, 4, []⟩]

theorem exhaustedScope (e : Loaded load a) :
    Scoped os.profile a.b (exhaustedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (g.observed (d := 236) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 240) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exhaustedExit (e : Loaded load a) {m : Bytes} (c : Base a s 236)
    (out : Mirror a.b.extent (view (bytes s.mem) a.b.state) m) :
    ∃ z, Runs a (exhaustedLog a.b ++ exitLog a.b) s z ∧ Done 2 a m z := by
  have p := c.here
  let u60 := opd2800040 s
  have r59 := site59 e p
  have p60 : At a u60 240 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r59
  have eq : u60.pc + 8 = a.b.entry + BitVec.ofNat 64 248 := by
    rw [p60.pc,BitVec.add_assoc];rfl
  have r := site60 e p60
  let v := op14000002 u60
  have done : Epilogue a m v :=
    ⟨p60.frame,out,c.bank,p60.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  have value : reg v 0 = 2 := rfl
  obtain ⟨z,last,result,_⟩ := restore_exit e done eq value
  exact ⟨z,(run.append r).append last,result⟩

def sentLog (p : Buffers) : List Event :=
  [⟨p.entry + 228, 4, []⟩,
   ⟨p.entry + 232, 4, []⟩]

theorem sentScope (e : Loaded load a) :
    Scoped os.profile a.b (sentLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (g.observed (d := 228) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 232) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem sentExit (e : Loaded load a) {m : Bytes} (c : Base a s 228)
    (out : Mirror a.b.extent (view (bytes s.mem) a.b.state) m) :
    ∃ z, Runs a (sentLog a.b ++ exitLog a.b) s z ∧ Done 0 a m z := by
  have p := c.here
  let u58 := opd2800000 s
  have r57 := site57 e p
  have p58 : At a u58 232 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r57
  have eq : u58.pc + 16 = a.b.entry + BitVec.ofNat 64 248 := by
    rw [p58.pc,BitVec.add_assoc];rfl
  have r := site58 e p58
  let v := op14000004 u58
  have done : Epilogue a m v :=
    ⟨p58.frame,out,c.bank,p58.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  have value : reg v 0 = 0 := rfl
  obtain ⟨z,last,result,_⟩ := restore_exit e done eq value
  exact ⟨z,(run.append r).append last,result⟩

theorem rollbackExit (e : Loaded load a) (c : Active a s 244)
    (fail : a.x.answer = ⟨1,a.x.arena⟩) :
    ∃ z, Runs a (rejectLog a.b ++ exitLog a.b) s z ∧
      Done (BitVec.ofNat 64 a.x.answer.status) a a.x.answer.state z := by
  rw [fail]
  exact rejectExit e c.toBase (c.view.inputs e.geometry e.input).1

end Quic.CryptoOut.ARM64
