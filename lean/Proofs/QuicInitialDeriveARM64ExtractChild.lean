import Proofs.QuicInitialDeriveARM64ExtractCall

namespace Quic.InitialDerive.ARM64.Extract
open Quic.HkdfExtract (atByte within Stack slice)
open Quic.HkdfExtract.ARM64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256.ARM64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : BitVec 64} {s : Arm64.State}
variable {ikm : List UInt8}

structure ChildEffect (low dst : BitVec 64) (s t : Arm64.State) (ikm : List UInt8) : Prop where
  live : t.status = .Running
  preserved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = atByte low 816
  status : (t.readReg64 .x0) = 0
  result : ∀ i : Fin 32, (initial ikm)[i.val]? =
    some (UInt8.ofBitVec (t.mem.read8 (atByte dst i.val)))
  frame : ∀ p, ¬ within low 816 p → ¬ within (atByte low 976) 128 p → ¬ within dst 32 p →
    t.mem.cells p = s.mem.cells p

def Inner (base : BitVec 64) (s : Arm64.State) (ikm : List UInt8) (inner : List InstructionObservation) :=
  EntryTrace base (extractCallee base s) (block salt) (block ikm) 128 inner

theorem child (p : Prepared base low dst s salt ikm) :
    ∃ t inner, Run base s (events base s inner) t ∧
      NativeExecution base s (events base s inner) t ∧
      Inner base s ikm inner ∧ (events base s inner).length ≤ 22000 ∧
      ChildEffect low dst s t ikm := by
  obtain ⟨t,inner,run,result,trace,bound⟩ := serial p.call
  rw [blockSize,blockSize,show salt.length = 20 from rfl] at bound
  have limit : ∀ i : Fin 21, entryStepBound 20 i.val + 5 ≤ 22000 := by decide +kernel
  have small := Nat.le_trans bound (limit ⟨ikm.length,Nat.lt_succ_of_le p.second⟩)
  refine ⟨t,inner,path run,run,trace,small,result.live,result.saved,result.link,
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
    apply result.frame a trivial
    · rw [p.frame]
      exact fun h => stk (p.area.stack.sub (by decide) (by decide) a h)
    · rw [p.args.workspace]
      exact fun h => stk (p.area.stack.sub (by decide) (by decide) a h)
    · rw [p.scratch,blockSize]
      have eq : atByte low 976 + 8#64 = atByte low 984 := by
        rw [atByte,atByte,BitVec.add_assoc];rfl
      rw [eq]
      intro hit
      change (slice low 984 (88 + ikm.length)).Contains a at hit
      apply scratch
      change (slice low 976 128).Contains a
      rw [p.area.stack.mem (by decide)] at hit ⊢
      have := p.second
      omega
    · rw [entryMac,p.output]
      exact dstAway

theorem public_log {t : Arm64.State} {ikmᵣ : List UInt8} {xs ys : List InstructionObservation}
    (p : Prepared base low dst s salt ikm) (r : Prepared base low dst t salt ikmᵣ)
    (same : ikm.length = ikmᵣ.length)
    (link : s.readReg64 .lr = t.readReg64 .lr)
    (l : Inner base s ikm xs) (u : Inner base t ikmᵣ ys) :
    events base s xs = events base t ys :=
  events_equal (a:=block salt) (b:=block salt) (c:=block ikm) (d:=block ikmᵣ) (cap:=128)
    ⟨p.pc.trans r.pc.symm,p.sp.trans r.sp.symm,link,p.key.trans r.key.symm,
    p.message.trans r.message.symm,p.scratch.trans r.scratch.symm,p.output.trans r.output.symm,
    rfl,rfl,rfl,by rw [blockSize,blockSize,same]⟩ l u

#print axioms child
#print axioms public_log

end Quic.InitialDerive.ARM64.Extract
