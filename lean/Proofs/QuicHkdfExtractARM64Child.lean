import Proofs.QuicHkdfExtractARM64Call

namespace Quic.HkdfExtract.ARM64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (Routine stackRegion EncodedByteList)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256.ARM64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : BitVec 64} {s : Arm64.State}
variable {salt ikm : Argument}

structure ChildEffect (low dst : BitVec 64) (s t : Arm64.State) (salt ikm : Argument) : Prop where
  live : t.status = .Running
  preserved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = atByte low 816
  status : (t.readReg64 .x0) = 0
  result : ∀ i : Fin 32, (reference salt ikm)[i.val]? =
    some (UInt8.ofBitVec (t.mem.read8 (atByte dst i.val)))
  frame : ∀ p, ¬ within low 816 p → ¬ within (atByte low 928) 160 p → ¬ within dst 32 p →
    t.mem.cells p = s.mem.cells p

def Inner (base : BitVec 64) (s : Arm64.State) (salt ikm : Argument) (inner : List InstructionObservation) :=
  EntryTrace base (extractCallee base s) (block salt) (block ikm) 160 inner

theorem child (p : Prepared base low dst s salt ikm) :
    ∃ t inner, Run base s (events base s inner) t ∧
      NativeExecution base s (events base s inner) t ∧
      Inner base s salt ikm inner ∧ (events base s inner).length ≤ 21746 ∧
      ChildEffect low dst s t salt ikm := by
  obtain ⟨t,inner,run,result,trace,bound⟩ := serial p.call
  rw [count p.first,count p.second] at bound
  refine ⟨t,inner,path run,run,trace,bound,result.live,result.saved,result.link,
    result.sp.trans p.sp,?_,?_,?_⟩
  · rw [result.status,success salt p.second]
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
    · rw [p.scratch,count p.second]
      have eq : atByte low 928 + 8#64 = atByte low 936 := by
        rw [atByte,atByte,BitVec.add_assoc];rfl
      rw [eq]
      intro hit
      change (slice low 936 120).Contains a at hit
      apply scratch
      change (slice low 928 160).Contains a
      rw [p.area.stack.mem (by decide)] at hit ⊢
      omega
    · rw [entryMac,p.output]
      exact dstAway

theorem public_log {t : Arm64.State} {salt' ikm' : Argument} {xs ys : List InstructionObservation}
    (p : Prepared base low dst s salt ikm) (r : Prepared base low dst t salt' ikm')
    (link : s.readReg64 .lr = t.readReg64 .lr)
    (l : Inner base s salt ikm xs) (u : Inner base t salt' ikm' ys) :
    events base s xs = events base t ys :=
  events_equal (a:=block salt) (b:=block salt') (c:=block ikm) (d:=block ikm') (cap:=160)
    ⟨p.pc.trans r.pc.symm,p.sp.trans r.sp.symm,link,p.key.trans r.key.symm,
    p.message.trans r.message.symm,p.scratch.trans r.scratch.symm,p.output.trans r.output.symm,
    rfl,(count p.first).trans (count r.first).symm,rfl,(count p.second).trans (count r.second).symm⟩ l u

#print axioms child
#print axioms public_log

end Quic.HkdfExtract.ARM64
