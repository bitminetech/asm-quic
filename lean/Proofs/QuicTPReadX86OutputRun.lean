import Proofs.QuicTPReadX86OutputWord

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



open Quic.TPWrite.X86_64 (moveByte emptyStep)
variable {off src dst count : Nat}

def transferLog (p : Profile) (b : Buffers) (off src dst count : Nat) :=
  copyLog (outputByteLog p b off src dst) 0 count ++ [⟨b.entry+BitVec.ofNat 64 off,2,[]⟩]

theorem transferLength (p : Profile) (b : Buffers) :
    (transferLog p b off src dst count).length = count+1 := by
  rw [transferLog,List.length_append,copyLog_length _ (k := 1) (fun _ => rfl)]
  simp

theorem transfer (e : Loaded l a) (c : Children Cpu)
    (plan : Transfer os.profile a.b off src dst count)
    (h : CommitAt a s off) (fromPtr : s.regs.rsi = cell os.profile a.b src)
    (toPtr : s.regs.rdi = fieldAddr a.b dst) (len : s.regs.rcx = BitVec.ofNat 64 count) :
    ∃ t, Route engine os.profile a.b c
      ((transferLog os.profile a.b off src dst count).map Observation.step) s t ∧
      CommitAt a t (off+2) ∧ CopiedPrefix os.profile a.b (bytes s.mem) (bytes t.mem) src dst count ∧
      t.regs.rsi = relativeAddress (cell os.profile a.b src) count := by
  have start : Moving a s (bytes s.mem) off src dst count 0 :=
    ⟨h,by simpa [relativeAddress] using fromPtr,by simpa [relativeAddress] using toPtr,
      len,.start _ _ _ _ _⟩
  obtain ⟨u,r0,done⟩ := rounds_run (cpu := engine) (p := os.profile) (b := a.b) (c := c)
    (outputByteLog os.profile a.b off src dst) (fun i t => Moving a t (bytes s.mem) off src dst count i)
    count (fun _ hi _ h => h.round e c plan hi) start
  have mark := done.entry
  have z : u.regs.rcx = 0 := by rw [done.remaining,Nat.sub_self];rfl
  let t := {u with rip := u.rip+2}
  have path : Path engine os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 off,2,[]⟩] u t := by
    have r := wrapperAt e.geometry (size os _) off moveByte
      (by rcases plan.site with rfl|rfl <;> decide +kernel)
      (Framed.text e mark.frame).wrapper mark.pc mark.live
      (by rcases plan.site with rfl|rfl <;> decide +kernel)
      (emptyStep u mark.live z) (.nil _)
    have zero : u.regs.rcx = 0#64 := z
    simpa [observe,moveByte,zero,mark.pc,t] using r
  have scope : Scoped os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 off,2,[]⟩] :=
    .cons (e.geometry.observed (d := off) (by rw [size os];rcases plan.site with rfl|rfl <;> decide)
      (by decide) noAccess) .empty
  refine ⟨t,?_,⟨mark.frame.sameMem rfl,mark.live,?_,mark.sp,mark.conn,mark.df,mark.ambient,mark.bank⟩,done.buffer,done.fromPtr⟩
  · rw [transferLog,List.map_append];exact r0.append (.block path scope)
  · change u.rip+2 = _
    rw [mark.pc,BitVec.add_assoc,BitVec.ofNat_add];rfl

end Quic.TPRead.X86_64
