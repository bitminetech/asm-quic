import Proofs.QuicExpandLabelRISCV64FixedPair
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


open Quic.HkdfExtract.RISCV64 (Loaded LocalFetch path Run)
open Quic.RISCV64.LinuxRAM Quic.TlsHash.RISCV64.Native

structure Returned (q : Scope) (low : Addr) (s : CPU) (x : Input) (m out : SailPort.Machine)
    (trace : List (List Access)) (t : CPU) : Prop where
  run : Run m trace out
  view : Match q out t
  frame : Frame q m out
  grants : ∀ e ∈ trace, ∀ a ∈ e, GrantAt q a
  effect : Effect low s t x
  fixed : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r

theorem retire {q : Scope} {m : SailPort.Machine} {trace : List (List Access)}
    (P : Platform q) (F : LocalFetch q base) (v : Match q m s) (h : Loaded q base s)
    (run : ProgramExecution base s trace t) (e : Effect low s t x) (g : ABI.Guarded base trace) :
    ∃ out, Returned q low s x m out trace t := by
  obtain ⟨out,ran,agree,frame,grants⟩ := path P F v h run
  refine ⟨out,ran,agree,frame,grants,e,fun r hr => ?_⟩
  exact Quic.HkdfExtract.RISCV64.ABI.preserved h (by rcases hr with rfl|rfl <;> decide) run (g r hr)

theorem sail {q q' : Scope} {m m' : SailPort.Machine}
    (P : Platform q) (F : LocalFetch q base) (v : Match q m s) (h : Loaded q base s)
    (P' : Platform q') (F' : LocalFetch q' base) (v' : Match q' m' t) (h' : Loaded q' base t)
    (p : Prepared base low s x) (p' : Prepared base low t y)
    (same : SameSize x y) (link : s.reg 1 = t.reg 1) :
    ∃ a b xs out out', Returned q low s x m out xs a ∧ Returned q' low t y m' out' xs b ∧
      xs.length ≤ 90000 := by
  have publicArgs : (invocation p).Public (invocation p') :=
    ⟨arguments p.staged.admitted p'.staged.admitted same,p.sp.trans p'.sp.symm,link⟩
  have ok : (hkdfExpand (Quic.ExpandLabel.key x) (info x) x.length 208 88).status = 0 := by
    rw [success p.staged.admitted]
    rfl
  obtain ⟨a,b,xs,left,right,one,two,guarded,bound⟩ := ABI.pair publicArgs (keySize p.staged.admitted) ok
  obtain ⟨out,r⟩ := retire P F v h left (effect p one) guarded
  obtain ⟨out',r'⟩ := retire P' F' v' h' right (effect p' two) guarded
  exact ⟨a,b,xs,out,out',r,r',Nat.le_trans bound (budget p.staged.admitted)⟩

#print axioms sail

end Quic.ExpandLabel.RISCV64
