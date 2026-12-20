import Proofs.QuicOnClientHelloARM64ReaderRuns

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
variable {r : ReaderPlan os.profile} {lo : Address} {xs : Wire} {t : Arm64.State}
  {log : ReaderLog} {n : Nat}

theorem resumeReader {choice : Selection} (e : Loaded l a) (h : Calling a r s lo xs)
    (c : Carried a s choice) (done : ReadDone a r s lo xs log n t) :
    ExitAt a t 1952 ∧ Carried a t choice ∧
      reg t 0 = (BitVec.ofNat 64 n) := by
  have g := e.geometry
  have kept : ∀ v : Address, TPRead.Registered.untouched os.profile (r.buffers a.b lo (endOf lo xs)) v →
      bytes t.mem v.toNat = bytes s.mem v.toNat := done.kept
  have bank : Saved os.profile a.b (bytes t.mem) (saved a.initial) := by
    apply h.bank.reader _ g kept
    intro i v mem
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
      cases os <;> decide
  have fr : Framed a t := by
    apply h.frame.extend
    refine ⟨?_,done.restored.2.2.2.2.2.1,done.restored.2.2.2.2.2.2⟩
    intro v out
    have guard : untouched os.profile a.b v :=
      ⟨fun hit => out (.inl hit),fun hit => out (.inr (.inl hit)),fun hit => out (.inr (.inr (.inl hit))),
       fun hit => out (.inr (.inr (.inr hit)))⟩
    have eq := kept _ (g.readerKept r lo (endOf lo xs) guard)
    change Quic.StreamAdvance.ARM64.bytes t.mem v.toNat = Quic.StreamAdvance.ARM64.bytes s.mem v.toNat at eq
    rw [Quic.StreamAdvance.ARM64.bytes_address,Quic.StreamAdvance.ARM64.bytes_address] at eq
    exact congrArg UInt8.toBitVec eq
  obtain ⟨pc,sp,live,vec,regKeep,_,_⟩ := done.restored
  have atBack : t.pc = a.b.entry+1952 := by
    change t.pc = a.b.entry + BitVec.ofNat 64 (readerResume os.profile) at pc
    rw [show readerResume os.profile = 1952 by cases os <;> rfl] at pc
    exact pc
  have stack : t.sp = a.b.fp os.profile := by
    have start := h.admitted.loaded.stack
    change s.sp = a.b.fp os.profile - BitVec.ofNat 64 os.profile.stack at start
    change t.sp = s.sp at sp
    rw [sp,start,show BitVec.ofNat 64 os.profile.stack = 0 by cases os <;> rfl];simp
  have x18 : reg t 18 = reg s 18 := regKeep 18 (by decide)
  refine ⟨⟨fr,live,atBack,stack,⟨vec.trans h.ambient.1,x18.trans h.ambient.2⟩,bank⟩,⟨?_,?_,?_,?_⟩,done.returned⟩
  · exact (regKeep 20 (by decide)).trans c.tls
  · exact (regKeep 24 (by decide)).trans c.key
  · exact (regKeep 26 (by decide)).trans c.group
  · exact (regKeep 25 (by decide)).trans c.length

end Quic.OnClientHello.ARM64
