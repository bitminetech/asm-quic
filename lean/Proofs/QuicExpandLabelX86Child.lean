import Proofs.QuicExpandLabelX86Call
import Proofs.QuicExpandLabelFrame

namespace Quic.ExpandLabel.X86_64
open X86 Crypto.X86_64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256.X86_64
open Crypto.Reference (hkdfBlockCount hkdfExpand)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Quic.HkdfExtract (atByte within Stack slice plus)
open Quic.HkdfExtract.X86_64 (Grants Images Run path)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {base low : Val} {s t u : Cpu} {x y : Input}

structure Effect (low : Val) (s t : Cpu) (x : Input) : Prop where
  live : t.ms = none
  direction : t.flags.df = false
  platform : platformState t = platformState s
  preserved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  sp : t.regs.get .rsp = atByte low 864
  status : t.regs.get .rax = 0
  result : ∀ i < x.length, (reference x)[i]? =
    some (UInt8.ofBitVec (t.mem.read (atByte low (1296+i))))
  frame : ∀ a, OutOfScope low 864 896 a → t.mem.read a = s.mem.read a

theorem effect {xs : List Event} (h : Prepared base low s x)
    (run : LinkedExecution base (grants base low).authority s xs t)
    (r : ExpandResult (buffers low 864 896) s t (Quic.ExpandLabel.key x) (info x) x.length (fun _ => True)) :
    Effect low s t x := by
  have ok : (hkdfExpand (Quic.ExpandLabel.key x) (info x) x.length 208 88).status = 0 := by
    rw [success h.staged.admitted]
    rfl
  refine ⟨r.live,r.direction,run.platform,r.saved,r.pc,?_,r.status.trans (congrArg (BitVec.ofNat 64) ok),
    fun i hi => outputByte (k:=896) (r.success ok) hi,?_⟩
  · rw [r.sp,h.sp,atByte,atByte,BitVec.add_assoc];rfl
  · have l : Layout low 1440 864 896 := ⟨h.area.stack,by decide,by decide,by decide⟩
    exact fun a away => untouched l h.staged.admitted away (r.frame a trivial)

theorem child (p : Prepared base low s x) (q : Prepared base low t y)
    (same : SameSize x y)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) :
    ∃ a b xs, Run base (grants base low) s xs a ∧ Run base (grants base low) t xs b ∧
      xs.length ≤ 95000 ∧ Effect low s a x ∧ Effect low t b y := by
  have publicArgs : (invocation p).Public (invocation q) :=
    ⟨arguments p.staged.admitted q.staged.admitted same,p.sp.trans q.sp.symm,link⟩
  obtain ⟨a,b,xs,left,right,one,two,bound⟩ := ExpandInvocation.executions_agree publicArgs
  exact ⟨a,b,xs,path left,path right,Nat.le_trans bound (budget p.staged.admitted),
    effect p left one,effect q right two⟩

#print axioms child

end Quic.ExpandLabel.X86_64
