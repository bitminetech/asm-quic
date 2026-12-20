import Proofs.QuicOnEEX86ReaderRuns

namespace Quic.OnEE.X86_64
open X86
open Quic.Baseline Quic.OnEE.Registered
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

open Quic.TPRead (Wire)
variable {r : ReaderPlan os.profile} {lo : Address} {xs : Wire} {t : Cpu}
  {log : ReaderLog} {n : Nat}

def resumeLog (b : Buffers) : List Event :=
  [⟨b.entry+546,2,[]⟩]

theorem resumeScope (e : Loaded l a) : Scoped os.profile a.b (resumeLog a.b) := by
  exact Scoped.cons (e.geometry.observed (d := 546) (by rw [size os];decide) (by decide) noAccess) .empty

theorem resumeReader (e : Loaded l a) (h : Calling a r s lo xs) (done : ReadDone a r s lo xs log n t) :
    ∃ u, Route engine os.profile a.b (children a r) ((resumeLog a.b).map Observation.step) t u ∧
      Ready a u ∧ u.regs.rax = BitVec.ofNat 64 n ∧
      bytes u.mem = bytes t.mem := by
  have g := e.geometry
  have kept : ∀ v : Address, TPRead.Registered.untouched os.profile (r.buffers a.b lo (endOf lo xs)) v →
      bytes t.mem v.toNat = bytes s.mem v.toNat := done.kept
  have bank : Saved os.profile a.b (bytes t.mem) (saved a.initial) := by
    apply h.bank.reader _ g kept
    intro i v mem
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;>
      cases os <;> decide
  have fr : Framed a t := by
    apply h.frame.extend
    intro v out
    have guard : untouched os.profile a.b v :=
      ⟨fun hit => out (.inl hit),fun hit => out (.inr (.inl hit)),fun hit => out (.inr (.inr hit))⟩
    have eq := kept _ (g.readerKept r lo (endOf lo xs) guard)
    change Quic.StreamAdvance.X86_64.bytes t.mem v.toNat = Quic.StreamAdvance.X86_64.bytes s.mem v.toNat at eq
    rw [Quic.StreamAdvance.X86_64.bytes_address,Quic.StreamAdvance.X86_64.bytes_address] at eq
    exact congrArg UInt8.toBitVec eq
  obtain ⟨pc,sp,live,_,ambient⟩ := done.restored
  have atBack : t.rip = a.b.entry+546 := by
    change t.rip = a.b.entry + BitVec.ofNat 64 (readerResume os.profile) at pc
    rw [show readerResume os.profile = 546 by cases os <;> rfl] at pc
    exact pc
  have stack : t.regs.rsp = a.b.fp os.profile := by
    have start := h.admitted.loaded.stack
    change s.regs.rsp = a.b.fp os.profile - BitVec.ofNat 64 os.profile.stack at start
    change t.regs.rsp = s.regs.rsp+8 at sp
    rw [sp,start,show os.profile.stack = 8 by cases os <;> rfl]
    exact BitVec.sub_add_cancel _ _
  have jump := at_inst546 e fr live atBack
  have path : Path engine os.profile a.b (resumeLog a.b) t (inst546 t) := by
    simpa [resumeLog,observe,atBack] using jump
  have run := Route.block (c := children a r) path (resumeScope e)
  have target : t.rip + 2 + 19 = a.b.entry + 567 := by
    rw [atBack];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+567) = true :=
    (e.executable _ (g.site (d := 567) (by rw [size os];decide))).2
  rw [inst546,target,Cpu.setRipChecked,if_pos canon] at run
  exact ⟨_,run,⟨fr,live,rfl,stack,ambient.trans h.ambient,bank⟩,done.returned,rfl⟩

end Quic.OnEE.X86_64
