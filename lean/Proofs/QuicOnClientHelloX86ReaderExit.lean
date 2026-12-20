import Proofs.QuicOnClientHelloX86ReaderRuns

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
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

theorem resumeReader {choice : Selection} (e : Loaded l a) (h : Calling a r s lo xs)
    (c : Carried a s choice) (done : ReadDone a r s lo xs log n t) :
    ExitAt a t 2434 ∧ Carried a t choice ∧
      t.regs.rax = (BitVec.ofNat 64 n) := by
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
      ⟨fun hit => out (.inl hit),fun hit => out (.inr (.inl hit)),fun hit => out (.inr (.inr (.inl hit))),
       fun hit => out (.inr (.inr (.inr hit)))⟩
    have eq := kept _ (g.readerKept r lo (endOf lo xs) guard)
    change Quic.StreamAdvance.X86_64.bytes t.mem v.toNat = Quic.StreamAdvance.X86_64.bytes s.mem v.toNat at eq
    rw [Quic.StreamAdvance.X86_64.bytes_address,Quic.StreamAdvance.X86_64.bytes_address] at eq
    exact congrArg UInt8.toBitVec eq
  obtain ⟨pc,sp,live,preserved,ambient⟩ := done.restored
  have atBack : t.rip = a.b.entry+2434 := by
    change t.rip = a.b.entry + BitVec.ofNat 64 (readerResume os.profile) at pc
    rw [show readerResume os.profile = 2434 by cases os <;> rfl] at pc
    exact pc
  have stack : t.regs.rsp = a.b.fp os.profile := by
    have start := h.admitted.loaded.stack
    change s.regs.rsp = a.b.fp os.profile - BitVec.ofNat 64 os.profile.stack at start
    change t.regs.rsp = s.regs.rsp+8 at sp
    rw [sp,start,show os.profile.stack = 8 by cases os <;> rfl]
    exact BitVec.sub_add_cancel _ _
  have key : Saved os.profile a.b (bytes s.mem) [(8,keyWord a.b choice)] := by
    constructor
    intro i x m
    simp only [List.mem_singleton,Prod.mk.injEq] at m
    obtain ⟨rfl,rfl⟩ := m
    exact c.key
  have key' := key.reader (fun i x m => by
    simp only [List.mem_singleton,Prod.mk.injEq] at m
    rw [m.1];cases os <;> decide) g kept
  refine ⟨⟨fr,live,atBack,stack,ambient.trans h.ambient,bank⟩,⟨?_,key'.value _ _ (by simp),?_,?_⟩,done.returned⟩
  · exact (preserved .rbp (by simp [Quic.HeapFree.X86_64.preserved])).trans c.tls
  · exact (preserved .r12 (by simp [Quic.HeapFree.X86_64.preserved])).trans c.group
  · exact (preserved .r13 (by simp [Quic.HeapFree.X86_64.preserved])).trans c.length

end Quic.OnClientHello.X86_64
