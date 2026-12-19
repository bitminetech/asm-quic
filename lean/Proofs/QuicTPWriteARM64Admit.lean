import Expected.QuicTPWriteARM64Children
import Proofs.QuicTPWriteTicket
import Proofs.QuicTPWriteARM64Frame

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : Varint}

theorem Loaded.bound (e : Loaded l a) : Bound l a.calls a.b :=
  ⟨e.located.entry,e.incoming.1,e.link,e.located⟩

theorem Loaded.own (e : Loaded l a) : Bound a.caller a.calls a.b := e.caller.symm ▸ e.bound

structure Prepared {os : OS} (a : Invocation os) (k : Fin 6) (key v : Varint) (s : State) : Prop where
  framed : Framed a s
  pc : s.pc = a.b.child .integer
  live : s.status = .Running
  sp : s.sp = a.b.childSP os.profile
  arg : TPInt.ARM64.ptr s 0 = field os.profile a.b 0
  value : TPInt.ARM64.ptr s 1 = field os.profile a.b 8
  cap : TPInt.ARM64.ptr s 2 = field os.profile a.b 16
  out : TPInt.ARM64.ptr s 3 = field os.profile a.b 32
  idWord : s.mem.read64 (field os.profile a.b 0) = BitVec.ofNat 64 key.val
  valueWord : s.mem.read64 (field os.profile a.b 8) = BitVec.ofNat 64 v.val
  available : s.mem.read64 (field os.profile a.b 16) = 17
  link : TPInt.ARM64.ptr s 30 = continuation (a.calls k)

theorem Loaded.away (e : Loaded l a) (k : Fin 6) :
    TPInt.ARM64.Away (a.b.child .integer) (continuation (a.calls k)) := by
  have link := e.link k
  have dest := e.located.child k
  rw [show (callSite os.profile k).kind = .integer by cases (callSite os.profile k).kind; rfl,
    (a.calls k).entryIdentity,link.1] at dest
  have fact : ∀ k : Fin 6, TPInt.ARM64.Away (callSite os.profile k).entry
      ((callSite os.profile k).edge.site + BitVec.ofNat 64 os.profile.callLength) := by
    unfold TPInt.ARM64.Away TPInt.ARM64.widthBase TPInt.ARM64.writerBase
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
  unfold TPInt.ARM64.Away TPInt.ARM64.widthBase TPInt.ARM64.writerBase
  rw [aux,shifted,shifted]
  exact fact k

theorem Loaded.resume (e : Loaded l a) (z : Environment a) (k : Fin 6) :
    (continuation (a.calls k)).toNat % 4 = 0 := by
  rw [continuation,e.bound.call k,BitVec.add_assoc,← BitVec.ofNat_add]
  have ok : ∀ i : Fin 6, callOffset os.profile i + os.profile.callLength < (a.b.code os.profile).size := by
    rw [size]
    cases os <;> decide +kernel
  have align : ∀ i : Fin 6, (callOffset os.profile i + os.profile.callLength) % 4 = 0 := by
    cases os <;> decide +kernel
  have eq := Quic.HeapAlloc.Registered.offset_nat e.geometry.code (d := callOffset os.profile k + os.profile.callLength)
    (w := 1) (ok k) (by decide)
  change (a.b.entry + _).toNat = a.b.entry.toNat + _ at eq
  rw [eq,Nat.add_mod,z.aligned,align]

theorem Prepared.lower (h : Prepared a k key v s) (e : Loaded l a) :
    TPInt.ARM64.stackBase s = a.b.stackBase os.profile := by
  rw [TPInt.ARM64.stackBase,h.sp,← e.geometry.stackLayout.1]
  cases os <;> rfl

theorem Prepared.ticketFor (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a) :
    ∃ c : TPInt.Registered.Load (TPInt.ARM64.registered (profile os)),
      Ticket a.caller a.calls a.b k
        TPInt.ARM64.RegisteredTarget.body Vlen.ARM64.imageBytes Vput.ARM64.imageBytes
        s.mem.read8 (exec a) c :=
  ticket e.geometry e.own z.slide k z.mapped (MemoryFrame.outside h.framed) (by cases os <;> rfl)

end Quic.TPWrite.ARM64
