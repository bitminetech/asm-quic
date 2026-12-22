import Proofs.QuicHkdfExtractX86Call

namespace Quic.HkdfExtract.X86_64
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
variable {salt ikm : Argument}

structure Effect (base low dst : Val) (s t : Cpu) (salt ikm : Argument) : Prop where
  live : t.ms = none
  platform : platformState t = platformState s
  preserved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  sp : t.regs.get .rsp = atByte low 848
  status : t.regs.get .rax = 0
  result : ∀ i : Fin 32, (reference salt ikm)[i.val]? =
    some (UInt8.ofBitVec (t.mem.read (atByte dst i.val)))
  frame : ∀ p, ¬ (grants base low dst).write p → t.mem.read p = s.mem.read p

def log (base : Val) (s : Cpu) (salt ikm : Argument) :=
  events base s (block salt) (block ikm) 160

theorem child (p : Prepared base low dst s salt ikm) :
    ∃ t, Run base (grants base low dst) s (log base s salt ikm) t ∧
      (log base s salt ikm).length ≤ 21027 ∧ Effect base low dst s t salt ikm := by
  obtain ⟨t,run,result,bound⟩ := serial p.call
  rw [count p.first,count p.second] at bound
  refine ⟨t,path run,bound, result.live,run.platform,result.saved,result.link,?_,?_,?_,?_⟩
  · rw [result.stack,p.sp,atByte,atByte,BitVec.add_assoc]
    rfl
  · rw [result.status,success salt p.second]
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
    · rw [p.scratch,count p.second]
      have eq : atByte low 992 + 8#64 = atByte low 1000 := by
        rw [atByte,atByte,BitVec.add_assoc];rfl
      rw [eq]
      intro hit
      change (slice low 1000 120).Contains a at hit
      apply off
      refine Or.inr (Or.inl ?_)
      change (slice low 992 160).Contains a
      rw [p.area.stack.mem (by decide)] at hit ⊢
      omega
    · rw [entryMac,p.output]
      exact fun h => off (.inr (.inr h))

theorem public_log {t : Cpu} {salt' ikm' : Argument}
    (p : Prepared base low dst s salt ikm) (r : Prepared base low dst t salt' ikm') :
    log base s salt ikm = log base t salt' ikm' :=
  events_equal p.live r.live ⟨p.sp.trans r.sp.symm,p.key.trans r.key.symm,
    p.message.trans r.message.symm,p.scratch.trans r.scratch.symm,p.output.trans r.output.symm,
    rfl,(count p.first).trans (count r.first).symm,rfl,(count p.second).trans (count r.second).symm⟩

#print axioms child
#print axioms public_log

end Quic.HkdfExtract.X86_64
