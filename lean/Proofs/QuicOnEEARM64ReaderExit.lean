import Proofs.QuicOnEEARM64ReaderRuns

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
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

def resumeLog (b : Buffers) : List Event :=
  [⟨b.entry+480,4,[]⟩]

theorem resumeScope (e : Loaded l a) : Scoped os.profile a.b (resumeLog a.b) := by
  exact Scoped.cons (e.geometry.observed (d := 480) (by rw [size os];decide) (by decide) noAccess) .empty

theorem resumeReader (e : Loaded l a) (h : Calling a r s lo xs) (done : ReadDone a r s lo xs log n t) :
    ∃ u, Route engine os.profile a.b (children a r) ((resumeLog a.b).map Observation.step) t u ∧
      Ready a u ∧ reg u 0 = BitVec.ofNat 64 n ∧
      bytes u.mem = bytes t.mem := by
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
      ⟨fun hit => out (.inl hit),fun hit => out (.inr (.inl hit)),fun hit => out (.inr (.inr hit))⟩
    have eq := kept _ (g.readerKept r lo (endOf lo xs) guard)
    change Quic.StreamAdvance.ARM64.bytes t.mem v.toNat = Quic.StreamAdvance.ARM64.bytes s.mem v.toNat at eq
    rw [Quic.StreamAdvance.ARM64.bytes_address,Quic.StreamAdvance.ARM64.bytes_address] at eq
    exact congrArg UInt8.toBitVec eq
  obtain ⟨pc,sp,live,vec,regKeep,_,_⟩ := done.restored
  have atBack : t.pc = a.b.entry+480 := by
    change t.pc = a.b.entry + BitVec.ofNat 64 (readerResume os.profile) at pc
    rw [show readerResume os.profile = 480 by cases os <;> rfl] at pc
    exact pc
  have stack : t.sp = a.b.fp os.profile := by
    have start := h.admitted.loaded.stack
    change s.sp = a.b.fp os.profile - BitVec.ofNat 64 os.profile.stack at start
    change t.sp = s.sp at sp
    rw [sp,start,show BitVec.ofNat 64 os.profile.stack = 0 by cases os <;> rfl];simp
  have jump := at_inst480 e fr live atBack
  have path : Path engine os.profile a.b (resumeLog a.b) t (inst480 t) := jump
  have target : (inst480 t).pc = a.b.entry + 504 := by
    change t.pc+24 = _
    rw [atBack,BitVec.add_assoc];rfl
  have x18 : reg t 18 = reg s 18 := regKeep 18 (by decide)
  exact ⟨_,.block path (resumeScope e),
    ⟨fr,live,target,stack,⟨vec.trans h.ambient.1,x18.trans h.ambient.2⟩,bank⟩,done.returned,rfl⟩

end Quic.OnEE.ARM64
