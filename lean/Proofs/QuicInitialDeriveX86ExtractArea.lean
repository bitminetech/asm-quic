import Expected.QuicInitialDeriveX86ExtractScope
import Proofs.QuicHkdfExtractStack
import Proofs.QuicHkdfExtractX86Path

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

theorem Area.body (a : Area base low dst) (r : Routine) (hr : r ∈ localBodies)
    (i : Nat) (hi : i < r.image.size) :
    text base (routineAddress base r + BitVec.ofNat 64 i) :=
  .inr ⟨r,hr,caller_region_contains_offset ⟨_,_⟩ (a.codeEnd r hr) i hi⟩

theorem Area.blocked (a : Area base low dst) (p : Val) (code : text base p) :
    ¬ (grants base low dst).write p := by
  obtain ⟨stk,mac⟩ := a.readOnly p code
  rintro (work | scratch | output)
  · apply stk
    unfold within at *
    omega
  · exact stk (a.stack.sub (i:=1040) (j:=128) (by decide) (by decide) p scratch)
  · exact mac output

theorem Area.code (a : Area base low dst) (r : Routine) (hr : r ∈ localBodies)
    (i : Nat) (hi : i < r.image.size) :
    canonical (routineAddress base r + BitVec.ofNat 64 i) = true ∧
      (grants base low dst).authority.executable (routineAddress base r + BitVec.ofNat 64 i) :=
  ⟨a.textValid _ (a.body r hr i hi),a.body r hr i hi⟩

theorem Area.slot (a : Area base low dst) (off : Nat) (bound : off+8 ≤ 1168) :
    ReadWord (grants base low dst).authority (atByte low off) := by
  intro i hi
  rw [atByte,BitVec.add_assoc,← BitVec.ofNat_add]
  have hit : (slice low off 8).Contains (atByte low (off + i)) := by
    rw [a.stack.mem (by omega),a.stack.index (by omega)]
    omega
  exact ⟨a.stackValid _ (a.stack.absolute (i:=off+i) (by omega)),.inl
    (a.stack.sub (by omega) bound _ hit)⟩

structure HmacArgs (low dst : Val) (s : Cpu) : Prop where
  sp : s.regs.get .rsp = atByte low 824
  salt : s.regs.get .rdi = atByte low 880
  ikm : s.regs.get .rsi = atByte low 928
  scratch : s.regs.get .rdx = atByte low 1040
  output : s.regs.get .rcx = dst

theorem HmacArgs.workspace (h : HmacArgs low dst s) : entryWorkspace s = slice low 0 824 := by
  simp [entryWorkspace,h.sp,slice,atByte,BitVec.add_sub_cancel]

theorem HmacArgs.key (h : HmacArgs low dst s) : entryInputKey s 48 = slice low 880 48 := by
  rw [entryInputKey,h.salt];rfl

theorem HmacArgs.msg (h : HmacArgs low dst s) : entryMessage s 48 = slice low 928 48 := by
  rw [entryMessage,h.ikm];rfl

theorem HmacArgs.buf (h : HmacArgs low dst s) : entryScratch s 128 = slice low 1040 128 := by
  rw [entryScratch,h.scratch];rfl

theorem HmacArgs.ret (h : HmacArgs low dst s) : entryReturn s = slice low 824 8 := by
  rw [entryReturn,h.sp];rfl

theorem HmacArgs.mac (h : HmacArgs low dst s) : entryMac s = ⟨dst,32⟩ := by
  rw [entryMac,h.output]

theorem fetchAuthority (a : Area base low dst) (h : HmacArgs low dst s) (loaded : Images base s.mem) :
    EntryFetchAuthority base s 128 (grants base low dst).authority := by
  refine ⟨a.code entry (by simp [localBodies]), ?_, a.code key (by simp [localBodies]), ?_,
    a.code finish (by simp [localBodies]), ?_, loaded.bodies finish (by simp [localBodies]), ?_, ?_⟩
  · exact fun i hi => a.blocked _ (a.body entry (by simp [localBodies]) i hi)
  · exact fun i hi => a.blocked _ (a.body key (by simp [localBodies]) i hi)
  · exact fun i hi => a.blocked _ (a.body finish (by simp [localBodies]) i hi)
  · rw [h.buf]
    exact fun _ member => Or.inr (Or.inl member)
  · rw [h.sp];exact a.slot 824 (by decide)

end Quic.InitialDerive.X86_64.Extract
