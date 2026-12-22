import Proofs.QuicInitialDeriveX86ExtractResources
import Proofs.QuicInitialDeriveReference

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
variable {salt ikm : List UInt8}

structure Prepared (base low dst : Val) (s : Cpu) (salt ikm : List UInt8) : Prop where
  area : Area base low dst
  code : Images base s.mem
  live : s.ms = none
  forward : s.flags.df = false
  pc : s.rip = routineAddress base extract
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  sp : s.regs.get .rsp = atByte low 840
  key : s.regs.get .rdi = atByte low 880
  message : s.regs.get .rsi = atByte low 928
  scratch : s.regs.get .rdx = atByte low 1040
  output : s.regs.get .rcx = dst
  first : salt.length ≤ 20
  second : ikm.length ≤ 20
  saltAt : EncodedByteList (byteView s.mem) (atByte low 880) (block salt)
  ikmAt : EncodedByteList (byteView s.mem) (atByte low 928) (block ikm)
  size : s.mem.readSize .q (atByte low 1040) = 128

namespace Prepared

variable (p : Prepared base low dst s salt ikm)
include p

theorem push : s.regs.get .rsp - 16#64 = atByte low 824 := by
  rw [p.sp,atByte,atByte,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem args : HmacArgs low dst (extractCallee base s) := by
  exact ⟨(extractCallee_stack _ _ p.live).trans p.push,
    (extractCallee_reg base s .rdi (by decide) p.live).trans p.key,
    (extractCallee_reg base s .rsi (by decide) p.live).trans p.message,
    (extractCallee_reg base s .rdx (by decide) p.live).trans p.scratch,
    (extractCallee_reg base s .rcx (by decide) p.live).trans p.output⟩

theorem unchanged (a : Val) (off : ¬ (slice low 824 8).Contains a) :
    (byteView (extractCallee base s).mem).cells a = (byteView s.mem).cells a := by
  rw [extractCallee_mem _ _ p.live,p.push,byteView_write64]
  exact write64_cells_outside _ _ _ _ (caller_outside_delta _
    (p.area.stack.valid (by decide) (by decide)) a off)

theorem preserved {j : Nat} (start : 832 ≤ j) (bound : j+48 ≤ 1248)
    {x : List UInt8} (ok : x.length ≤ 20) (stored : EncodedByteList (byteView s.mem) (atByte low j) (block x)) :
    EncodedByteList (byteView (extractCallee base s).mem) (atByte low j) (block x) := by
  have away : (slice low 824 8).Disjoint (slice low j 48) :=
    p.area.stack.disjoint (by decide) (by omega) (by omega)
  exact stored.preserved (layout ok) (extent:=48) (Nat.le_refl _)
    (p.area.stack.valid (i:=j) (by omega) bound)
    (fun a h => p.unchanged a fun hit => away a ⟨hit,h⟩)

theorem childCode : Images base (extractCallee base s).mem := by
  have eq (a : Val) (hit : text base a) :
      (extractCallee base s).mem.read a = s.mem.read a := by
    rw [← byteView_read,← byteView_read s.mem]
    exact read8_of_cell _ (p.unchanged a fun h =>
      (p.area.readOnly a hit).1 (p.area.stack.sub (by decide) (by decide) a h))
  constructor
  · intro i hi
    exact (eq _ (.inl (caller_region_contains_offset (imageRegion (shaAddress base))
      p.area.shaEnd i hi))).trans (p.code.sha i hi)
  · intro r hr i hi
    exact (eq _ (p.area.body r hr i hi)).trans (p.code.bodies r hr i hi)

theorem capacity : (extractCallee base s).mem.readSize .q (atByte low 1040) = 128 := by
  rw [← p.size,byteView_read64,byteView_read64 s.mem]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  apply p.unchanged
  have away : (slice low 824 8).Disjoint (slice low 1040 8) :=
    p.area.stack.disjoint (by decide) (by decide) (by decide)
  exact fun hit => away _ ⟨hit,caller_region_contains_offset _ (p.area.stack.valid
    (i:=1040) (j:=8) (by decide) (by decide)) _ i.isLt⟩

theorem linkWord : (extractCallee base s).mem.readSize .q ((extractCallee base s).regs.get .rsp) =
    routineAddress base extract + 9#64 := by
  rw [extractCallee_mem _ _ p.live,extractCallee_stack _ _ p.live,read64_write64]

end Prepared
end Quic.InitialDerive.X86_64.Extract
