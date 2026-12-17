import Proofs.QuicShellReceiveX86Length
import Proofs.QuicShellReceiveRegions

namespace Quic.ShellUDP.Receive.X86_64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

open Quic.ShellSockaddr (Within)

def preparedArgs (os : OS) (t : Cpu) :=
  if os = .windows then
    Receive.Args.mk t.regs.rax t.regs.rcx t.regs.rdx t.regs.r8 t.regs.r9
      (t.mem.readSize .q (t.regs.rsp+32)) (t.mem.readSize .q (t.regs.rsp+40))
  else args os t

theorem lowFd (fd : Word) (small : fd.toNat < 2^31) : Value.trunc .d fd = fd := by
  apply BitVec.eq_of_toNat_eq
  change (fd &&& 4294967295#64).toNat = _
  rw [BitVec.toNat_and]
  change fd.toNat &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]

theorem homeSlot (g : Geometry .receive .windowsX86 p) {x : Address} {d : Nat}
    (lo : 32 ≤ d) (hi : d ≤ 40) (hit : Within (plus (p.frame .receive .windowsX86) d) 8 x) :
    transient .windows p x ∧ (p.frame .receive .windowsX86).toNat + d ≤ x.toNat ∧
    x.toNat < (p.frame .receive .windowsX86).toNat + d + 8 := by
  have room := g.room d 8 (by change d+8 ≤ 136;omega) (by decide)
  have hr := withinSelf (Nat.le_trans room.2 g.stackValid) hit
  change (plus (p.frame .receive .windowsX86) d).toNat ≤ x.toNat ∧
    x.toNat < (plus (p.frame .receive .windowsX86) d).toNat+8 at hr
  rw [frameOffset g (by change d < 136;omega)] at hr
  refine ⟨⟨withinRegion g.stackValid room hit,?_⟩,hr⟩
  change x.toNat < (p.frame .receive .windowsX86).toNat+88
  omega

def home (m : Mem) (f : Word) :=
  (m.writeSize .q (f+32) (f+48)).writeSize .q (f+40) (f+80)

theorem homeWrites (g : Geometry .receive .windowsX86 p) (m : Mem) :
    let f := p.frame .receive .windowsX86
    MemoryFrame (transient .windows p) m (home m f) ∧
      (home m f).readSize .q (f+32) = f+48 ∧ (home m f).readSize .q (f+40) = f+80 ∧
      (home m f).readSize .d (f+80) = m.readSize .d (f+80) := by
  let f := p.frame .receive .windowsX86
  let b := m.writeSize .q (f+32) (f+48)
  have first : MemoryFrame (Within (plus f 32) 8) m b :=
    MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have second : MemoryFrame (Within (plus f 40) 8) b (home m f) :=
    MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  refine ⟨(MemoryFrame.weaken first (fun _ h => (homeSlot g (by decide) (by decide) h).1)).trans
    (MemoryFrame.weaken second (fun _ h => (homeSlot g (by decide) (by decide) h).1)),?_,
    Quic.DerIntGet.X86_64.readWordWrite _ _ _,?_⟩
  · refine (MemoryFrame.read64 second (f+32) ?_).trans (Quic.DerIntGet.X86_64.readWordWrite _ _ _)
    intro i hi touched
    have lo := (homeSlot g (by decide) (by decide) touched).2.1
    have endAt := (homeSlot g (d := 32) (by decide) (by decide) (x := f+32+BitVec.ofNat 64 i) ⟨i,hi,rfl⟩).2.2
    omega
  · have away (d : Nat) (a : 32 ≤ d) (b : d ≤ 40) (i : Nat) (hi : i < 4)
        (hit : Within (plus f d) 8 (f+80+BitVec.ofNat 64 i)) : False := by
      have last := (homeSlot g a b hit).2.2
      have low := (withinSelf (Nat.le_trans (lengthRoom g).2 g.stackValid)
        (x := f+80+BitVec.ofNat 64 i) ⟨i,hi,rfl⟩).1
      change (lenPtr .windowsX86 p).toNat ≤ _ at low
      rw [lenNat g] at low
      change (p.frame .receive .windowsX86).toNat+80 ≤ _ at low
      omega
    exact (MemoryFrame.readN second (f+80) 4 (away _ (by decide) (by decide))).trans
      (MemoryFrame.readN first (f+80) 4 (away _ (by decide) (by decide)))

theorem afterScratch (g : Geometry .receive (profile os) p)
    (h : LoopState os p s w past i off n u)
    (scratch : MemoryFrame (transient os p) u.mem t.mem) :
    Frame os p s.mem t.mem ∧ Stored os p s t.mem ∧
    Journal p w past off ((model os).reader s) ((model os).reader t) := by
  have fr : Before os p u.mem t.mem := MemoryFrame.weaken scratch (fun _ hit => hit.1)
  have min := h.log.minimum
  have high := h.log.high
  exact ⟨MemoryFrame.trans h.broad (MemoryFrame.weaken fr (fun _ hit => .inl hit)),
    h.stored.extend g scratch,h.log.keep (keptBefore g fr high)
      (congrArg some (partWord g fr (d := 16) (by omega)))⟩

structure Prepared (os : OS) (p : Key) (s : Cpu) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (loc : Nat) (port : Port) (q : Query) (t : Cpu) : Prop
    extends LoopState os p s w past i off loc t where
  hit : w.sockets[i]? = some fd
  handle : t.regs.r13 = fd
  ptr : t.regs.r14 = plus p.list off
  room : off+2112 ≤ p.extent
  params : Arguments (profile os) p port (preparedArgs os t)
    (t.mem.readSize .d) q

end Quic.ShellUDP.Receive.X86_64.ReceiveProof
