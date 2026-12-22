import Expected.QuicMaybeKeyUpdateARM64Resources
import Proofs.QuicMaybeKeyUpdateARM64Decision

namespace Quic.MaybeKeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.ExpandLabel.ARM64 (OS)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.NextRxKeys.ARM64 (wordRead)

set_option maxRecDepth 25000
set_option maxHeartbeats 2200000
variable {base delta a p : Address} {s t u v x y : State} {os : OS} {k : Nat}

structure Started (base : Address) (s t : State) : Prop where
  sp : t.sp = stack s
  owner : reg t 19 = reg s 19
  st : reg t 27 = reg s 27
  link : reg t 30 = base+132
  mem : t.mem = saves s 6

theorem savedCells (e : Entry base s) {a : Address} (h : free s a) :
    (saves s 6).cells a = s.mem.cells a := by
  apply savedAway s 6 (by decide)
  rintro i hi rfl
  exact slotBusy e hi h

def front (base : Address) (s : State) :=
  pathLog base s ++ [⟨base+128,4,[]⟩]

theorem prepare (e : Entry base s) (g : Grants os base s) (yes : due (control s)) :
    ∃ t, Path base s (front base s) t ∧ Started base s t ∧
      Quic.KeyUpdate.ARM64.Entry (updatePC base) t ∧
      Quic.KeyUpdate.ARM64.Grants os (updatePC base) t := by
  obtain ⟨t,p,r⟩ := decision e
  rw [if_pos yes] at r
  have pc : t.pc = base+128 := r.pc
  have q := one (s:=t) (k:=32) (r.image e) (by decide) pc r.live dec32 (op32_eq _ _)
  let u := op32 t
  have mem : u.mem = saves s 6 := r.mem
  have al : u.spAligned = true := by
    change t.spAligned = _
    simpa [State.spAligned,r.sp] using e.innerAligned
  have a := g.update u r.sp r.conn (r.keep e) (fun x h => by rw [mem];exact savedCells e h)
  have high : 1824 ≤ u.sp.toNat := by
    change 1824 ≤ t.sp.toNat
    rw [r.sp,stackNat e]
    have := e.room
    omega
  refine ⟨u,p.trans q,⟨r.sp,r.conn,r.st,?_,r.mem⟩,⟨?_,r.live,al,high,
    a.codeEnd,a.code,a.codeFree,a.readStack,a.writeStack,a.inputs,a.labels,a.allowed,a.phaseBit,
    a.roleRead,a.phaseRead,a.phaseWrite,a.sentWrite,a.firstWrite,a.hpRead,a.hpWrite,
    a.workRead,a.workWrite,a.copyCode,a.copyFree,a.copyRead,a.copyWrite,a.slotWrite⟩,a.grants⟩
  · change t.pc+4 = _
    rw [pc,BitVec.add_assoc];rfl
  · change t.pc+(-53184) = _
    rw [pc,BitVec.add_assoc,updatePC,BitVec.sub_eq_add_neg];rfl

theorem Started.role (r : Started base s t) (e : Entry base s) :
    t.mem.read64 (reg t 19+16) = s.mem.read64 (reg s 19+16) := by
  rw [r.owner,r.mem,wordRead,wordRead]
  apply Quic.InstallKeys.wordSame
  exact fun _ hi => prefixOutside e _ ((e.layout.part (i:=16) (k:=8) (by decide) (by decide)).away hi)

theorem Started.public (r : Started base s t) (q : Started base x y)
    (e : Entry base s) (f : Entry base x) (pub : Public s x) :
    Quic.KeyUpdate.ARM64.Public t y := by
  refine ⟨?_,r.owner.trans (pub.2.1.trans q.owner.symm),r.link.trans q.link.symm,?_⟩
  · rw [r.sp,q.sp,stack,stack,pub.1]
  · exact (r.role e).trans (pub.2.2.2.2.2.2.trans (q.role f).symm)

theorem childNat (e : Entry base s) : (stack s-1824).toNat = s.sp.toNat-1920 := by
  have := e.room
  have pos := stackNat e
  have h := Quic.ExpandLabel.ARM64.minusNat (stack s) 1824 (by omega)
  exact h.trans (by omega)

structure Changed (base : Address) (s t u : State) : Prop where
  live : u.status = .Running
  pc : u.pc = base+132
  sp : u.sp = stack s
  owner : reg u 19 = reg s 19
  st : reg u 27 = reg s 27
  keep : Retained s.mem u.mem
  slots : ∀ i < 96, u.mem.cells (offset (stack s) i) = (saves s 6).cells (offset (stack s) i)
  cells : ∀ a, free s a → ¬writable (pointers base s) a → u.mem.cells a = s.mem.cells a
  rotated : Quic.KeyUpdate.Post (bottom s) 1824 (pointers base s) t.mem.read8 u.mem.read8

theorem Started.changed (r : Started base s t) (e : Entry base s) {log}
    (exec : Quic.KeyUpdate.ARM64.RunTo os (updatePC base) t u log) (keep : Retained t.mem u.mem)
    (cells : ∀ a, Quic.KeyUpdate.ARM64.clear t a → u.mem.cells a = t.mem.cells a) :
    Changed base s t u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,ip,sp,_,regs,post⟩ := exec
  have saved : Retained s.mem t.mem := by rw [r.mem];exact (prefixPath e).keeps
  have scope : writable (Quic.KeyUpdate.ARM64.pointers 0 t) = writable (pointers base s) := by
    funext a
    simp only [writable,Quic.KeyUpdate.ARM64.pointers,pointers,r.owner]
  have space : t.sp.toNat = s.sp.toNat-96 := by rw [r.sp,stackNat e]
  have room := e.room
  refine ⟨live,ip.trans r.link,sp.trans r.sp,(regs 0).trans r.owner,(regs 8).trans r.st,
    saved.trans keep,?_,?_,?_⟩
  · intro i hi
    rw [cells _ ?_,r.mem]
    refine ⟨Or.inr (by rw [space,slotNat e hi];omega),?_⟩
    rw [scope]
    exact fun w => slotBusy e hi ((off e).mpr
      (e.layout.connection.apart _ (e.layout.writes (p:=pointers base s) w)))
  · intro a f no
    rw [cells a ?_,r.mem,savedCells e f]
    refine ⟨?_,by rw [scope];exact no⟩
    unfold Quic.KeyUpdate.ARM64.free
    unfold free at f
    omega
  · have low : Quic.KeyUpdate.ARM64.bottom t = bottom s := by
      rw [Quic.KeyUpdate.ARM64.bottom,r.sp,stack,BitVec.sub_sub];rfl
    have ptr : Quic.KeyUpdate.ARM64.pointers (updatePC base) t = pointers base s := by
      unfold Quic.KeyUpdate.ARM64.pointers Quic.KeyUpdate.ARM64.inner
      rw [show Quic.KeyUpdate.ARM64.reg t 19 = reg s 19 from r.owner,r.sp];rfl
    rw [low,ptr] at post
    exact post

end Quic.MaybeKeyUpdate.ARM64
