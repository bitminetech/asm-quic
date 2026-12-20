import Proofs.QuicOnClientHelloX86OctetFirst

namespace Quic.OnClientHello.X86_64.Octet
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

theorem childBase (e : Loaded l a) (k : ByteField) :
    a.b.child .rd8 = (a.calls (decoderSite os k)).actualEntry := by
  have child := e.located.child (decoderSite os k)
  rw [show (callSite (decoderSite os k)).kind = .rd8 by cases os <;> cases k <;> rfl] at child
  exact child

theorem executeByte (e : Loaded l a) (rest : Children Cpu) (k : ByteField)
    (cert : RegisteredEntry os (a.calls (decoderSite os k)) s)
    (input : Quic.Rd8.X86_64.input s = slot os.profile a.b 0)
    (capacity : Quic.Rd8.X86_64.availablePtr s = slot os.profile a.b 8)
    (output : Quic.Rd8.X86_64.output s = slot os.profile a.b 16)
    (stack : s.regs.rsp = a.b.fp os.profile - 8)
    (size : Quic.Rd8.X86_64.available s = 1)
    (returning : s.mem.readSize .q s.regs.rsp = resume k a.b) :
    ∃ t, Route engine os.profile a.b (Quic.OnClientHello.X86_64.decodedChildren a (decodedChildren a rest))
      [.nested .rd8 (.inr (.inl (wordLog os.profile a.b)))] s t ∧
      t.rip = resume k a.b ∧ Quic.Rd8.X86_64.NormalReturn s t ∧
      t.mem = Quic.Rd8.X86_64.referenceMemory s := by
  have entry : Quic.Rd8.X86_64.Entry (a.b.child .rd8) s := by
    rw [childBase e k]
    cases os <;> exact cert.core
  have trace : Quic.Rd8.X86_64.expectedTrace (a.b.child .rd8) s = wordLog os.profile a.b := by
    rw [Quic.Rd8.X86_64.expectedTrace,input,capacity,output,size,stack]
    rfl
  obtain ⟨t,fetch,mem,ret,bound⟩ := Quic.Rd8.X86_64.quic_rd8.equal.referenceStatus _ s entry
  rw [trace] at fetch bound
  have done : t.rip = resume k a.b := ret.1.trans returning
  have before := beforeReturn e k
  have jump : decoderReturn a s t := by
    refine ⟨_,fetch,?_,ret.1⟩
    rw [returning]
    exact before
  have unique : ∀ u, decoderReturn a s u → t = u := by
    rintro u ⟨log,steps,away,exit⟩
    rw [returning] at exit away
    exact firstUnique fetch steps before away done exit
  have witness : decoderWitness a s t (wordLog os.profile a.b) := by
    have kind : (callSite (decoderSite os k)).kind = .rd8 := by cases os <;> cases k <;> rfl
    exact ⟨decoderSite os k,kind,cert,trace.symm,fetch,ret,mem,bound⟩
  exact ⟨t,.call .rd8 (decoderPresent os) (congrArg some entry.pc) jump witness unique,done,ret,mem⟩

end Quic.OnClientHello.X86_64.Octet
