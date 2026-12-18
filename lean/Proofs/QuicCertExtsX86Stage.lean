import Expected.QuicCertExtsX86Machine
import Proofs.QuicCertExtsX86Children
import Proofs.QuicCertExtsGrants

namespace Quic.CertExts.X86_64
open X86
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CertExts.Registered

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s : Cpu} {i : Nat} {j : Site} {bs : List UInt8}

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

structure Staged (a : Invocation os) (s : Cpu) (j : Site) (i : Nat) (bs : List UInt8) : Prop where
  pc : s.rip = a.b.derEntry
  stack : s.regs.rsp = a.b.childSP os.profile
  link : s.mem.readSize .q s.regs.rsp = a.b.resume os.profile j
  live : s.ms = none
  base : s.regs.rdi = a.b.base
  count : s.regs.rsi = a.b.stage os.profile
  dest : s.regs.rdx = a.b.slot os.profile 16
  offset : Quic.DerNext.X86_64.offsetWord s = BitVec.ofNat 64 i
  extent : (s.mem.readSize .q (a.b.stage os.profile)).toNat = bs.length
  content : DerNext.slice s.mem.read (a.b.base + BitVec.ofNat 64 i) bs.length = bs
  text : Text a s.mem

theorem parserCanonical (e : Loaded l a) (k : Nat) (hi : k < 169) :
    canonical (DerNext.address a.b.derEntry k) = true := by
  have bound : k < (a.b.parser os.profile).size := by cases os <;> exact hi
  have pos := HeapAlloc.Registered.offset_nat e.geometry.parserValid (d := k) (w := 1) bound (by decide)
  refine (e.executable _ ⟨a.b.parser os.profile,by simp [Buffers.images],?_⟩).2
  change (a.b.parser os.profile).Contains ((a.b.parser os.profile).base + BitVec.ofNat 64 k)
  unfold Region.Contains
  rw [pos]
  omega

theorem stagedEntry (e : Loaded l a) (w : Within a.b i bs.length) (h : Staged a s j i bs) :
    Quic.DerNext.X86_64.alignedKey (os := os) (a.callee.der j) s = derKey os.profile a.b j i bs ∧
    Quic.DerNext.X86_64.AlignedLoaded os (a.callee.der j) s := by
  have r := e.link
  have g := e.geometry
  have sz : DerNext.prefixSize os.profile = 4 := by cases os <;> rfl
  have key : Quic.DerNext.X86_64.alignedKey (os := os) (a.callee.der j) s = derKey os.profile a.b j i bs := by
    let x := a.callee.der j
    change (⟨x.actualEntry, s.regs.rdi + Quic.DerNext.X86_64.offsetWord s, s.regs.rsi, s.regs.rdx, s.regs.rsp,
      DerNext.callReturn x, DerNext.slice s.mem.read (s.regs.rdi + Quic.DerNext.X86_64.offsetWord s)
        (s.mem.readSize .q (s.regs.rsi)).toNat⟩ : DerNext.Public) = _
    unfold x derKey
    rw [← r.child j,h.base,h.offset,h.count,h.dest,h.stack,r.resume,h.extent,h.content]
  refine ⟨key,r.identity j,h.pc.trans (r.child j),?_,?_,?_⟩
  · rw [← r.child j]
    intro k hi
    exact ⟨h.text.prefixCode k hi, parserCanonical e k (by change k < 4 at hi; omega)⟩
  · rw [key,h.base,h.offset]
    refine ⟨a.b.extent,g.derAligned j bs w,fun v m => (e.readable v (.inr (.inl m))).2,?_⟩
    intro v m
    refine (e.readable v (.inr (.inr ?_))).2
    have room := (g.slotInside (off := 0) (n := 16) (by decide) (by decide)).2
    simp only [inside,Buffers.slot,BitVec.add_zero,show BitVec.ofNat 64 0 = 0#64 by rfl] at room
    simp only [derKey,DerNext.descriptor,DerNext.region,Region.Contains] at m ⊢
    omega
  · obtain ⟨sub,entry,member,pc,call⟩ := r.sub g j
    rw [sz] at entry pc
    have ret : DerNext.callReturn sub = a.b.resume os.profile j :=
      (congrArg (fun x => x + BitVec.ofNat 64 os.profile.callLength) call).trans (r.resume j)
    have lower : Quic.DerNext.X86_64.key (os := os) sub (Quic.DerNext.X86_64.afterPrefix s) =
        DerNext.suffixKey os.profile (derKey os.profile a.b j i bs) := by
      rw [← key]
      unfold Quic.DerNext.X86_64.alignedKey Quic.DerNext.X86_64.key DerNext.suffixKey
      rw [pc,← r.child j,sz]
      simp only [DerNext.callReturn,call]
    refine ⟨sub,by rw [pc,← r.child j],call,⟨entry,member⟩,?_,?_,h.live,?_,?_,?_,?_,?_,?_⟩
    · rw [lower]
      exact g.derCall j bs w
    · change DerNext.address s.rip 4 = sub.actualEntry
      rw [pc,h.pc]
    · rw [pc]
      exact h.text.parser
    · change s.regs.rsp.toNat % 16 = 8
      rw [h.stack]
      cases os <;> exact g.facts.aligned
    · exact h.link.trans ret.symm
    · rw [ret]
      exact (e.executable _ ⟨_,List.mem_cons_self,g.returnMember j⟩).2
    · intro k member
      rw [pc,DerNext.address,DerNext.address,BitVec.add_assoc,← BitVec.ofNat_add]
      have bound : ∀ k ∈ Quic.DerNext.X86_64.offsets, k < 165 := by decide +kernel
      have := bound k member
      exact parserCanonical e (4+k) (by omega)
    · rw [pc,ret]
      cases os <;> exact g.returnOutside j

end Quic.CertExts.X86_64
