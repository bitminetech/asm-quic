import Proofs.QuicExpandLabelRISCV64Call
import Proofs.QuicExpandLabelFrame
import Proofs.QuicHkdfExtractRISCV64Path
namespace Quic.ExpandLabel.RISCV64
open Quic.HkdfExtract (atByte within Stack slice plus)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList)
open Crypto.RISCV64
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64
open Crypto.Reference (hkdfBlockCount hkdfExpand)
open Crypto.Baseline (Region)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {base low : BitVec 64} {s t u : CPU} {x y : Input}


open Quic.HkdfExtract.RISCV64 (Loaded LocalFetch path)
open Quic.RISCV64.LinuxRAM Quic.TlsHash.RISCV64.Native

structure Effect (low : Addr) (s t : CPU) (x : Input) : Prop where
  preserved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  pc : t.pc = s.reg 1
  sp : t.reg 2 = atByte low 928
  status : t.reg 10 = 0
  result : ∀ i < x.length, (reference x)[i]? =
    some (UInt8.ofBitVec (t.mem.read8 (atByte low (1440 + i))))
  frame : ∀ a, OutOfScope low 928 1040 a → t.mem.cells a = s.mem.cells a

theorem effect (h : Prepared base low s x)
    (r : ExpandResult (buffers low 928 1040) s t (Quic.ExpandLabel.key x) (info x) x.length (fun _ => True)) :
    Effect low s t x := by
  have ok : (hkdfExpand (Quic.ExpandLabel.key x) (info x) x.length 208 88).status = 0 := by
    rw [success h.staged.admitted]
    rfl
  refine ⟨r.saved,r.pc,r.sp.trans h.sp,r.status.trans (congrArg (BitVec.ofNat 64) ok),
    fun i hi => outputByte (k:=1040) (r.success ok) hi,?_⟩
  have l : Layout low 1520 928 1040 := ⟨h.stack,by decide,by decide,by decide⟩
  exact fun a away => untouched l h.staged.admitted away (r.frame a trivial)

theorem child (p : Prepared base low s x) (q : Prepared base low t y)
    (same : SameSize x y) (link : s.reg 1 = t.reg 1) :
    ∃ a b xs, ProgramExecution base s xs a ∧ ProgramExecution base t xs b ∧ xs.length ≤ 90000 ∧
      Effect low s a x ∧ Effect low t b y := by
  have publicArgs : (invocation p).Public (invocation q) :=
    ⟨arguments p.staged.admitted q.staged.admitted same,p.sp.trans q.sp.symm,link⟩
  obtain ⟨a,b,xs,left,right,one,two,bound⟩ := ExpandInvocation.executions_agree publicArgs
  exact ⟨a,b,xs,left,right,Nat.le_trans bound (budget p.staged.admitted),effect p one,effect q two⟩

#print axioms child

end Quic.ExpandLabel.RISCV64
