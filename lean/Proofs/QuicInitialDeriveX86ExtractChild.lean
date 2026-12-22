import Proofs.QuicInitialDeriveX86ExtractCall

namespace Quic.InitialDerive.X86_64.Extract
open Quic.HkdfExtract (atByte within Stack slice)
open Quic.HkdfExtract.X86_64
open X86 Crypto.X86_64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256.X86_64 (extract)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {base low dst : Val} {s : Cpu}
open Crypto.HKDFSHA256.X86_64
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.ARM64.Imported (write64_cells_outside read8_of_cell)
variable {ikm : List UInt8}

structure Effect (base low dst : Val) (s t : Cpu) (ikm : List UInt8) : Prop where
  live : t.ms = none
  platform : platformState t = platformState s
  preserved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  sp : t.regs.get .rsp = atByte low 848
  status : t.regs.get .rax = 0
  result : ∀ i : Fin 32, (initial ikm)[i.val]? =
    some (UInt8.ofBitVec (t.mem.read (atByte dst i.val)))
  frame : ∀ p, ¬ (grants base low dst).write p → t.mem.read p = s.mem.read p

def log (base : Val) (s : Cpu) (ikm : List UInt8) :=
  events base s (block salt) (block ikm) 128

theorem child (p : Prepared base low dst s salt ikm) :
    ∃ t, Run base (grants base low dst) s (log base s ikm) t ∧
      (log base s ikm).length ≤ 22000 ∧ Effect base low dst s t ikm := by
  obtain ⟨t,run,result,bound⟩ := serial p.call
  rw [blockSize,blockSize,show salt.length = 20 from rfl] at bound
  have limit : ∀ i : Fin 21, entryStepBound 20 i.val + 4 ≤ 22000 := by decide +kernel
  have small := Nat.le_trans bound (limit ⟨ikm.length,Nat.lt_succ_of_le p.second⟩)
  refine ⟨t,path run,small, result.live,run.platform,result.saved,result.link,?_,?_,?_,?_⟩
  · rw [result.stack,p.sp,atByte,atByte,BitVec.add_assoc]
    rfl
  · rw [result.status,success p.second]
    rfl
  · intro i
    have value := result.mac (room p.second)
    rw [p.output] at value
    have atI := congrArg (fun v => v[i.val]'i.isLt) value
    simp only [Crypto.ARM64.Imported.memoryBytes32,Vector.getElem_ofFn,Vector.getElem_map,
      byteView_read] at atI
    rw [byte_at,atByte,atI]
    rfl
  · intro a off
    apply result.frame a trivial
    · rw [extractFrame,p.push]
      exact fun h => off (.inl (p.area.stack.sub (i:=824) (j:=16) (by decide) (by decide) a h))
    · rw [p.args.workspace]
      exact fun h => off (.inl (p.area.stack.sub (by decide) (by decide) a h))
    · rw [p.scratch,blockSize]
      have eq : atByte low 1040 + 8#64 = atByte low 1048 := by
        rw [atByte,atByte,BitVec.add_assoc];rfl
      rw [eq]
      intro hit
      change (slice low 1048 (88 + ikm.length)).Contains a at hit
      apply off
      refine Or.inr (Or.inl ?_)
      change (slice low 1040 128).Contains a
      rw [p.area.stack.mem (by decide)] at hit ⊢
      have := p.second
      omega
    · rw [entryMac,p.output]
      exact fun h => off (.inr (.inr h))

theorem public_log {t : Cpu} {ikmᵣ : List UInt8}
    (p : Prepared base low dst s salt ikm) (r : Prepared base low dst t salt ikmᵣ)
    (same : ikm.length = ikmᵣ.length) :
    log base s ikm = log base t ikmᵣ :=
  events_equal p.live r.live ⟨p.sp.trans r.sp.symm,p.key.trans r.key.symm,
    p.message.trans r.message.symm,p.scratch.trans r.scratch.symm,p.output.trans r.output.symm,
    rfl,rfl,rfl,by rw [blockSize,blockSize,same]⟩

#print axioms child
#print axioms public_log

end Quic.InitialDerive.X86_64.Extract
