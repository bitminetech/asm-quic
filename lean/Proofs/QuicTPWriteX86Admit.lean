import Expected.QuicTPWriteX86Children
import Proofs.QuicTPWriteTicket
import Proofs.QuicTPWriteX86Frame

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : Varint}

theorem Loaded.bound (e : Loaded l a) : Bound l a.calls a.b :=
  ⟨e.located.entry,e.incoming.1,e.link,e.located⟩

theorem Loaded.own (e : Loaded l a) : Bound a.caller a.calls a.b := e.caller.symm ▸ e.bound

structure Prepared {os : OS} (a : Invocation os) (k : Fin 6) (key v : Varint) (s : Cpu) : Prop where
  framed : Framed a s
  pc : s.rip = a.b.child .integer
  live : s.ms = none
  sp : s.regs.rsp = a.b.childSP os.profile
  arg : s.regs.rdi = field os.profile a.b 0
  value : s.regs.rsi = field os.profile a.b 8
  cap : s.regs.rdx = field os.profile a.b 16
  out : s.regs.rcx = field os.profile a.b 32
  idWord : s.mem.readSize .q (field os.profile a.b 0) = BitVec.ofNat 64 key.val
  valueWord : s.mem.readSize .q (field os.profile a.b 8) = BitVec.ofNat 64 v.val
  available : s.mem.readSize .q (field os.profile a.b 16) = 17
  df : s.flags.df = false
  link : s.mem.readSize .q s.regs.rsp = continuation (a.calls k)

theorem Loaded.away (e : Loaded l a) (k : Fin 6) :
    TPInt.X86_64.Away (a.b.child .integer) (continuation (a.calls k)) := by
  have link := e.link k
  have dest := e.located.child k
  rw [show (callSite os.profile k).kind = .integer by cases (callSite os.profile k).kind; rfl,
    (a.calls k).entryIdentity,link.1] at dest
  have fact : ∀ k : Fin 6, TPInt.X86_64.Away (callSite os.profile k).entry
      ((callSite os.profile k).edge.site + BitVec.ofNat 64 os.profile.callLength) := by
    unfold TPInt.X86_64.Away TPInt.X86_64.widthBase TPInt.X86_64.writerBase
    cases os <;> decide +kernel
  rw [dest,continuation,(a.calls k).callIdentity,link.2.1]
  have aux (x y z u : Address) : x + u + y - (z+u) = x + y - z := by
    rw [BitVec.add_assoc x u y,BitVec.add_comm u y,← BitVec.add_assoc,BitVec.add_comm z u,
      ← BitVec.sub_sub,BitVec.add_sub_cancel]
  have shifted (x y z u w : Address) : x + u + y - (z+u-w) = x + y - (z-w) := by
    have swap : z+u-w = z-w+u := by
      rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_comm u,
        BitVec.add_assoc]
    rw [swap,aux]
  unfold TPInt.X86_64.Away TPInt.X86_64.widthBase TPInt.X86_64.writerBase
  rw [aux,shifted,shifted]
  exact fact k

theorem Loaded.resume (e : Loaded l a) (k : Fin 6) :
    canonical (continuation (a.calls k)) = true := by
  rw [continuation,e.bound.call k,BitVec.add_assoc,← BitVec.ofNat_add]
  have ok : ∀ i : Fin 6, callOffset os.profile i + os.profile.callLength < (a.b.code os.profile).size := by
    rw [size]
    cases os <;> decide +kernel
  exact (e.executable _ (offset_in e.geometry.code (a := a.b.entry) (w := (a.b.code os.profile).size)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ (ok k))).2

theorem Prepared.lower (h : Prepared a k key v s) (e : Loaded l a) :
    TPInt.X86_64.stackBase s = a.b.stackBase os.profile := by
  rw [TPInt.X86_64.stackBase,h.sp,← e.geometry.stackLayout.1]
  cases os <;> rfl

theorem Prepared.ticketFor (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    ∃ c : TPInt.Registered.Load (TPInt.X86_64.registered (profile os)),
      Ticket a.caller a.calls a.b k
        TPInt.X86_64.bytes Vlen.X86_64.bytes Vput.X86_64.bytes
        s.mem.read (exec a) c :=
  ticket e.geometry e.own z.slide k z.mapped h.framed (by cases os <;> rfl)

end Quic.TPWrite.X86_64
