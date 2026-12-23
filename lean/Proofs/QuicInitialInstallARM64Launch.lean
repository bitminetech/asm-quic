import Proofs.QuicInitialInstallARM64Local
namespace Quic.InitialInstall.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}




def launchLog (base : Address) (s : State) :=
  prefixLog base s.sp ++ [⟨base+28,4,[]⟩,⟨base+32,4,[]⟩,⟨base+36,4,[]⟩,⟨base+40,4,[]⟩]

structure Issued (base : Address) (s t : State) : Prop where
  pc : t.pc = childPC base
  live : t.status = .Running
  sp : t.sp = spot s 1904
  dst : reg t 0 = spot s 1904
  cid : reg t 1 = reg s 0
  conn : reg t 19 = reg s 19
  ret : reg t 30 = base+44
  fixed : Local s t.mem

theorem launch (e : Entry os base s) :
    ∃ t, Path (win os) base s (launchLog base s) t ∧ Issued base s t := by
  let z7 := saving base s 6
  have f := initial e
  have p7 := one (s:=z7) (k:=7) (f.code e) (by decide) rfl e.live (dec7 (win os)) (op7_eq _ _)
  let z8 := op7 z7
  have c8 : z8.pc = base+32 := by change base+28+4 = _;rw [BitVec.add_assoc];rfl
  have p8 := one (s:=z8) (k:=8) (f.code e) (by decide) c8 e.live (dec8 (win os)) (op8_eq _ _)
  let z9 := op8 z8
  have c9 : z9.pc = base+36 := by change z8.pc+4 = _;rw [c8,BitVec.add_assoc];rfl
  have p9 := one (s:=z9) (k:=9) (f.code e) (by decide) c9 e.live (dec9 (win os)) (op9_eq _ _)
  let z10 := op9 z9
  have c10 : z10.pc = base+40 := by change z9.pc+4 = _;rw [c9,BitVec.add_assoc];rfl
  have p10 := one (s:=z10) (k:=10) (f.code e) (by decide) c10 e.live (dec10 (win os)) (op10_eq _ _)
  have sp : z8.sp = spot s 1904 := by
    change s.sp-112-96 = _
    unfold spot bottom atByte;bv_omega
  refine ⟨_,(prefixPath e).trans (p7.trans (p8.trans (p9.trans p10))),?_,e.live,sp,?_,rfl,rfl,?_,f⟩
  · change z10.pc+(-48872) = _
    rw [c10,BitVec.add_assoc,childPC,BitVec.sub_eq_add_neg];rfl
  · change z8.sp+0 = _
    exact (BitVec.add_zero _).trans sp
  · change z10.pc+4 = _
    rw [c10,BitVec.add_assoc];rfl

#print axioms launch
end Quic.InitialInstall.ARM64
