import Expected.QuicDerTimeX86Machine
import Proofs.QuicDerTimeX86Children
import Proofs.QuicDerTimeGrants

namespace Quic.DerTime.X86_64
open X86
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DerTime.Registered

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s : Cpu} {i : Nat} {bs : List UInt8}

structure Staged (a : Invocation os) (s : Cpu) (i : Nat) (bs : List UInt8) : Prop where
  pc : s.rip = a.b.digitsEntry
  stack : s.regs.rsp = a.b.childSP os.profile
  link : s.mem.readSize .q s.regs.rsp = a.b.resume os.profile
  live : s.ms = none
  span : s.regs.rdi = a.b.stage os.profile + 8
  count : s.regs.rsi = a.b.stage os.profile
  dest : s.regs.rdx = a.b.field os.profile i
  extent : (s.mem.readSize .q (a.b.stage os.profile)).toNat = bs.length
  content : DerDigits.slice s.mem.read (a.b.stage os.profile + 8) bs.length = bs
  text : Text a s.mem

theorem stagedEntry (e : Loaded l a) (hi : i < 6) (len : bs.length ≤ 4) (h : Staged a s i bs) :
    Quic.DerDigits.X86_64.key (os := os) a.callee s = fieldKey os.profile a.b i bs ∧
    Quic.DerDigits.X86_64.Loaded os a.callee s := by
  have r := e.link
  have g := e.geometry
  have key : Quic.DerDigits.X86_64.key (os := os) a.callee s = fieldKey os.profile a.b i bs := by
    unfold Quic.DerDigits.X86_64.key fieldKey
    rw [←r.child,Quic.DerDigits.X86_64.extent,h.span,h.count,h.dest,h.stack,r.resume,h.extent,h.content]
  refine ⟨key,?_⟩
  have pc : s.rip = a.callee.actualEntry := h.pc.trans r.child
  refine ⟨r.identity.1,r.identity.2,?_,?_,pc,h.live,?_,?_,?_,?_,?_,?_⟩
  · rw [key]; exact g.fieldCall hi bs len
  · rw [key]
    refine g.spanBorrow hi len ?_
    intro v hv
    exact (e.readable v (.inr (.inr ⟨hv.1,hv.2⟩))).2
  · rw [←r.child]; exact h.text.parser
  · rw [h.stack]; cases os <;> exact g.facts.aligned
  · rw [h.link,r.resume]
  · rw [r.resume]
    exact (e.executable _ ⟨_,List.mem_cons_self,g.resumeMember⟩).2
  · intro j hj
    rw [←r.child]
    have small : ∀ j ∈ Quic.DerDigits.X86_64.offsets, j < 54 := by decide +kernel
    have sub : j < (a.b.parser os.profile).size := by cases os <;> exact small j hj
    have pos := HeapAlloc.Registered.offset_nat g.parserValid (d := j) (w := 1) sub (by decide)
    refine (e.executable _ ⟨a.b.parser os.profile,by simp [Buffers.images],?_⟩).2
    change (a.b.parser os.profile).Contains ((a.b.parser os.profile).base + BitVec.ofNat 64 j)
    unfold Region.Contains
    rw [pos]
    omega
  · rw [r.resume,←r.child]; cases os <;> exact g.resumeOutside

end Quic.DerTime.X86_64
