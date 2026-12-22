import Proofs.QuicInitialDeriveRISCV64ExtractCall

namespace Quic.InitialDerive.RISCV64.Extract
open Quic.HkdfExtract (atByte within Stack slice)
open Quic.HkdfExtract.RISCV64
open Crypto.RISCV64
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList)
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : BitVec 64} {s : CPU}
variable {ikm : List UInt8}
open Quic.RISCV64.LinuxRAM Quic.TlsHash.RISCV64.Native

structure ChildEffect (low dst : BitVec 64) (s t : CPU) (ikm : List UInt8) : Prop where
  preserved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  pc : t.pc = s.reg 1#5
  sp : (t.reg 2#5) = atByte low 912
  status : (t.reg 10#5) = 0
  result : ∀ i : Fin 32, (initial ikm)[i.val]? =
    some (UInt8.ofBitVec (t.mem.read8 (atByte dst i.val)))
  frame : ∀ p, ¬ within low 912 p → ¬ within (atByte low 1184) 128 p → ¬ within dst 32 p →
    t.mem.cells p = s.mem.cells p

def Inner (base : BitVec 64) (s : CPU) (ikm : List UInt8) (inner : List (List Access)) :=
  EntryTrace base (extractCallee base s) (block salt) (block ikm) 128 inner

theorem child {q : Scope} {m : SailPort.Machine} (P : Platform q) (F : LocalFetch q base)
    (v : Match q m s) (h : Loaded q base s) (p : Prepared base low dst s salt ikm) :
    ∃ t inner out, Run m (events base s inner) out ∧ Match q out t ∧ Frame q m out ∧
      (∀ e ∈ events base s inner, ∀ a ∈ e, GrantAt q a) ∧
      ProgramExecution base s (events base s inner) t ∧
      Inner base s ikm inner ∧ (events base s inner).length ≤ 22000 ∧
      ChildEffect low dst s t ikm := by
  obtain ⟨t,inner,run,result,trace,bound⟩ := serial p.call
  rw [blockSize,blockSize,show salt.length = 20 from rfl] at bound
  have limit : ∀ i : Fin 21, entryStepBound 20 i.val 128 + 6 ≤ 22000 := by decide +kernel
  have small := Nat.le_trans bound (limit ⟨ikm.length,Nat.lt_succ_of_le p.second⟩)
  obtain ⟨out,ran,agree,frame,grants⟩ := path P F v h run
  refine ⟨t,inner,out,ran,agree,frame,grants,run,trace,small,result.saved,result.link,
    result.sp.trans p.sp,?_,?_,?_⟩
  · rw [result.status,success p.second]
    rfl
  · intro i
    have value := result.mac (room p.second)
    rw [p.output] at value
    have atI := congrArg (fun v => v[i.val]'i.isLt) value
    simp only [Crypto.ARM64.Imported.memoryBytes32,Vector.getElem_ofFn,Vector.getElem_map] at atI
    rw [byte_at,atByte,atI]
    rfl
  · intro a stk scratch dstAway
    apply result.frame (room p.second) a trivial
    · rw [p.frame]
      exact fun h => stk (p.area.stack.sub (by decide) (by decide) a h)
    · rw [p.args.workspace]
      exact fun h => stk (p.area.stack.sub (by decide) (by decide) a h)
    · rw [p.scratch,blockSize]
      have eq : atByte low 1184 + 8#64 = atByte low 1192 := by
        rw [atByte,atByte,BitVec.add_assoc];rfl
      rw [eq]
      intro hit
      change (slice low 1192 (88 + ikm.length)).Contains a at hit
      apply scratch
      change (slice low 1184 128).Contains a
      rw [p.area.stack.mem (by decide)] at hit ⊢
      have := p.second
      omega
    · rw [entryMac,p.output]
      exact dstAway

theorem public_log {t : CPU} {ikmᵣ : List UInt8} {xs ys : List (List Access)}
    (p : Prepared base low dst s salt ikm) (r : Prepared base low dst t salt ikmᵣ)
    (same : ikm.length = ikmᵣ.length)
    (link : s.reg 1#5 = t.reg 1#5)
    (l : Inner base s ikm xs) (u : Inner base t ikmᵣ ys) :
    events base s xs = events base t ys :=
  events_equal (a:=block salt) (b:=block salt) (c:=block ikm) (d:=block ikmᵣ) (cap:=128)
    ⟨p.pc.trans r.pc.symm,p.sp.trans r.sp.symm,link,p.key.trans r.key.symm,
    p.message.trans r.message.symm,p.scratch.trans r.scratch.symm,p.output.trans r.output.symm,
    rfl,rfl,rfl,by rw [blockSize,blockSize,same]⟩ l u

#print axioms child
#print axioms public_log

end Quic.InitialDerive.RISCV64.Extract
