import Proofs.QuicCryptoOutRISCV64Return
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem exitScope (e : Loaded load a) :
    Scoped .linuxRV a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  refine Scoped.cons (g.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 0,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 0 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 198) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 8,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 8 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 16,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 16 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 202) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 24,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 24 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 32,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 32 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 206) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 40,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 40 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 48,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 48 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 210) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 56,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 56 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 64,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 64 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 214) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 72,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 72 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 218) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem Base.epilogue {pc : Nat} {m : Bytes} (c : Base a s pc)
    (out : Mirror a.b.extent (view (bytes a s) a.b.state) m) : Epilogue a m s :=
  ⟨c.framed,out,c.bank,c.sp⟩

def rejectLog (p : Buffers) : List Event :=
  [⟨p.entry + 194, 2, []⟩]

theorem rejectScope (e : Loaded load a) :
    Scoped .linuxRV a.b (rejectLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  refine Scoped.cons (g.observed (d := 194) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem rejectExit (e : Loaded load a) {m : Bytes} (c : Base a s 194)
    (out : Mirror a.b.extent (view (bytes a s) a.b.state) m) :
    ∃ z, Runs a (rejectLog a.b ++ exitLog a.b) s z ∧ Done 1 a m z := by
  have p := c.here
  rw [e.caller] at p
  obtain ⟨r,q⟩ := one_addi e p (by decide) (src := 0) (dst := 10) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u := regStep load.actualEntry 194 s 10 1
  change At (a := a) load u 196 at q
  have val : HasWord u 10 1 := word_set (n := 10) (validReg _ (by decide)) _
  let v := u
  have w := q
  have path := r
  have done : Epilogue a m v :=
    ⟨c.framed.mem w.frame rfl,out,c.bank,c.sp.regKeep (by decide)⟩
  have pc : v.regs.get? .PC = some (address a.b.entry 196) := by
    rw [e.entry];exact w.pc
  obtain ⟨z,last,result,_⟩ := restore_exit e done pc val
  have first : Runs a (rejectLog a.b) s v := by
    simp only [observe,e.width,List.cons_append,List.nil_append] at path
    unfold rejectLog
    rw [e.entry];exact path
  exact ⟨z,first.append last,result⟩

def exhaustedLog (p : Buffers) : List Event :=
  [⟨p.entry + 190, 2, []⟩,
   ⟨p.entry + 192, 4, []⟩]

theorem exhaustedScope (e : Loaded load a) :
    Scoped .linuxRV a.b (exhaustedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  refine Scoped.cons (g.observed (d := 190) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exhaustedExit (e : Loaded load a) {m : Bytes} (c : Base a s 190)
    (out : Mirror a.b.extent (view (bytes a s) a.b.state) m) :
    ∃ z, Runs a (exhaustedLog a.b ++ exitLog a.b) s z ∧ Done 2 a m z := by
  have p := c.here
  rw [e.caller] at p
  obtain ⟨r,q⟩ := one_addi e p (by decide) (src := 0) (dst := 10) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u := regStep load.actualEntry 190 s 10 2
  change At (a := a) load u 192 at q
  have val : HasWord u 10 2 := word_set (n := 10) (validReg _ (by decide)) _
  obtain ⟨rj,w⟩ := one_jal e q (by decide) (dest := 196) 4 rfl (pc_relative _ _ rfl) rfl
  let v := jumpStep load.actualEntry 192 u (address load.actualEntry 196)
  have path := r.append rj
  have done : Epilogue a m v :=
    ⟨c.framed.mem w.frame rfl,out,c.bank,(c.sp.regKeep (by decide)).jump⟩
  have pc : v.regs.get? .PC = some (address a.b.entry 196) := by
    rw [e.entry];exact w.pc
  obtain ⟨z,last,result,_⟩ := restore_exit e done pc val.jump
  have first : Runs a (exhaustedLog a.b) s v := by
    simp only [observe,e.width,List.cons_append,List.nil_append] at path
    unfold exhaustedLog
    rw [e.entry];exact path
  exact ⟨z,first.append last,result⟩

def sentLog (p : Buffers) : List Event :=
  [⟨p.entry + 186, 2, []⟩,
   ⟨p.entry + 188, 4, []⟩]

theorem sentScope (e : Loaded load a) :
    Scoped .linuxRV a.b (sentLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  refine Scoped.cons (g.observed (d := 186) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem sentExit (e : Loaded load a) {m : Bytes} (c : Base a s 186)
    (out : Mirror a.b.extent (view (bytes a s) a.b.state) m) :
    ∃ z, Runs a (sentLog a.b ++ exitLog a.b) s z ∧ Done 0 a m z := by
  have p := c.here
  rw [e.caller] at p
  obtain ⟨r,q⟩ := one_addi e p (by decide) (src := 0) (dst := 10) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u := regStep load.actualEntry 186 s 10 0
  change At (a := a) load u 188 at q
  have val : HasWord u 10 0 := word_set (n := 10) (validReg _ (by decide)) _
  obtain ⟨rj,w⟩ := one_jal e q (by decide) (dest := 196) 8 rfl (pc_relative _ _ rfl) rfl
  let v := jumpStep load.actualEntry 188 u (address load.actualEntry 196)
  have path := r.append rj
  have done : Epilogue a m v :=
    ⟨c.framed.mem w.frame rfl,out,c.bank,(c.sp.regKeep (by decide)).jump⟩
  have pc : v.regs.get? .PC = some (address a.b.entry 196) := by
    rw [e.entry];exact w.pc
  obtain ⟨z,last,result,_⟩ := restore_exit e done pc val.jump
  have first : Runs a (sentLog a.b) s v := by
    simp only [observe,e.width,List.cons_append,List.nil_append] at path
    unfold sentLog
    rw [e.entry];exact path
  exact ⟨z,first.append last,result⟩

theorem rollbackExit (e : Loaded load a) (c : Active a s 194)
    (fail : a.x.answer = ⟨1,a.x.arena⟩) :
    ∃ z, Runs a (rejectLog a.b ++ exitLog a.b) s z ∧
      Done (BitVec.ofNat 64 a.x.answer.status) a a.x.answer.state z := by
  rw [fail]
  exact rejectExit e c.toBase (c.view.inputs e.geometry e.input).1

end Quic.CryptoOut.RISCV64
