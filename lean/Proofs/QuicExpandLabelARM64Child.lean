import Proofs.QuicExpandLabelARM64Call
import Proofs.QuicExpandLabelFrame

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract (atByte within Stack slice plus)
open Quic.HkdfExtract.ARM64 (Run path)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList regionSlice)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256.ARM64
open Crypto.Reference (hkdfBlockCount hkdfExpand)
open Crypto.Baseline (Region)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {base low : BitVec 64} {s t u : Arm64.State} {x y : Input}


structure Effect (low : Addr) (s t : Arm64.State) (x : Input) : Prop where
  live : t.status = .Running
  preserved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = atByte low 832
  status : t.readReg64 .x0 = 0
  result : ∀ i < x.length, (reference x)[i]? =
    some (UInt8.ofBitVec (t.mem.read8 (atByte low (1232+i))))
  frame : ∀ a, ¬ within low 1296 a → t.mem.cells a = s.mem.cells a

theorem effect (h : Prepared base low s x)
    (r : ExpandResult (buffers low 832 832) s t (Quic.ExpandLabel.key x) (info x) x.length (fun _ => True)) :
    Effect low s t x := by
  have ok : (hkdfExpand (Quic.ExpandLabel.key x) (info x) x.length 208 88).status = 0 := by
    rw [success h.staged.admitted]
    rfl
  refine ⟨r.live,r.saved,r.pc,r.sp.trans h.sp,r.status.trans (congrArg (BitVec.ofNat 64) ok),
    fun i hi => outputByte (k:=832) (r.success ok) hi,?_⟩
  have l : Layout low 1408 832 832 := ⟨h.stack,by decide,by decide,by decide⟩
  exact fun a away => untouched l h.staged.admitted (OutOfScope.above l away) (r.frame a trivial)

theorem child (p : Prepared base low s x) (q : Prepared base low t y)
    (same : SameSize x y) (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ a b xs, Run base s xs a ∧ Run base t xs b ∧ xs.length ≤ 48294 ∧
      Effect low s a x ∧ Effect low t b y := by
  have publicArgs : (invocation p).Public (invocation q) :=
    ⟨arguments p.staged.admitted q.staged.admitted same,p.sp.trans q.sp.symm,link⟩
  obtain ⟨a,b,xs,left,right,one,two,bound⟩ := ExpandInvocation.execution_agrees publicArgs
  exact ⟨a,b,xs,path (left.native_execution one.live),path (right.native_execution two.live),
    Nat.le_trans bound (budget p.staged.admitted),effect p one,effect q two⟩

#print axioms child

end Quic.ExpandLabel.ARM64
