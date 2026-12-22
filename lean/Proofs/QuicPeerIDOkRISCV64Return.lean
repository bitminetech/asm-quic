import Proofs.QuicPeerIDOkRISCV64Scan


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y : Address}

theorem Written.temp (h : Written p base s t pc v) (pos : At p base s (set t next j x) pc2)
    (small : 5 ≤ j) (lt : j ≤ 17) : Written p base s (set t next j x) pc2 v := by
  have r : Reading p base s t t pc := ⟨h.fixed,rfl,h.ret⟩
  have f := r.other pos small lt
  exact ⟨f.fixed,f.ret,h.value⟩

structure Answered (p : Placement) (base : Address) (s t : RAMMachine) (v : Address) : Prop where
  fixed : Fixed p base s t 270
  value : rd p t (slot s 44) = v

theorem Written.finish (h : Written p base s t pc v) (pos : At p base s (jumped t x y) 270) :
    Answered p base s (jumped t x y) v :=
  ⟨h.fixed.jump pos,h.value⟩

private theorem At.equalRet (h : At p base s t (equalOff+42)) (e : Entry p base s perm)
    (even : m % 2 = 0) (ra : HasWord t 1 (offset base m)) :
    let u := jumped t (offset base (equalOff+44)) (offset base m)
    Path base t [quiet base (equalOff+42)] u ∧ At p base s u m := by
  have f := stageFrame h (offset base (equalOff+44))
  obtain ⟨zca,cfi⟩ := e.controls _ f
  have addr : (stage t (offset base (equalOff+44))).regs.get? .x1 = some (offset base m) :=
    (read_put_other _ _ _ _ (by decide)).trans ra
  have effect := run_link_return _ _ _ addr (read_put _ _ _) (aligned e (off:=m) even) zca cfi
  exact ⟨h.one e equal42 _ effect (read_put _ _ _),read_put _ _ _,
    frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩

def equalRetLog (base : Address) :=
  [quiet base (equalOff+34),quiet base (equalOff+36),quiet base (equalOff+38),quiet base (equalOff+40),quiet base (equalOff+42)]

theorem equalReturn (e : Entry p base s perm) (h : Written p base s t (equalOff+34) v) :
    ∃ u, Path base t (equalRetLog base) u ∧ Answered p base s u v := by
  have h0 := h
  obtain ⟨p0,a0⟩ := h0.fixed.pos.addi e (zero _) (.inl rfl) 10 (valid 10 (by decide)) 0 equal34
  have h1 := h0.temp a0 (by decide) (by decide)
  obtain ⟨p1,a1⟩ := h1.fixed.pos.addi e (zero _) (.inl rfl) 14 (valid 14 (by decide)) 0 equal36
  have h2 := h1.temp a1 (by decide) (by decide)
  obtain ⟨p2,a2⟩ := h2.fixed.pos.addi e (zero _) (.inl rfl) 15 (valid 15 (by decide)) 0 equal38
  have h3 := h2.temp a2 (by decide) (by decide)
  obtain ⟨p3,a3⟩ := h3.fixed.pos.addi e (zero _) (.inl rfl) 16 (valid 16 (by decide)) 0 equal40
  have h4 := h3.temp a3 (by decide) (by decide)
  obtain ⟨q,b⟩ := h4.fixed.pos.equalRet e (m:=270) (by decide) h4.ret
  exact ⟨_,p0.trans (p1.trans (p2.trans (p3.trans (q)))),h4.finish b⟩

private theorem At.compareRet (h : At p base s t (compareOff+40)) (e : Entry p base s perm)
    (even : m % 2 = 0) (ra : HasWord t 1 (offset base m)) :
    let u := jumped t (offset base (compareOff+44)) (offset base m)
    Path base t [quiet base (compareOff+40)] u ∧ At p base s u m := by
  have f := stageFrame h (offset base (compareOff+44))
  obtain ⟨zca,cfi⟩ := e.controls _ f
  have addr : (stage t (offset base (compareOff+44))).regs.get? .x1 = some (offset base m) :=
    (read_put_other _ _ _ _ (by decide)).trans ra
  have effect := run_link_return _ _ _ addr (read_put _ _ _) (aligned e (off:=m) even) zca cfi
  exact ⟨h.one e compare40 _ effect (read_put _ _ _),read_put _ _ _,
    frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩

def compareRetLog (base : Address) :=
  [quiet base (compareOff+36),quiet base (compareOff+40)]

theorem compareReturn (e : Entry p base s perm) (h : Written p base s t (compareOff+36) v) :
    ∃ u, Path base t (compareRetLog base) u ∧ Answered p base s u v := by
  have h0 := h
  obtain ⟨p0,a0⟩ := h0.fixed.pos.addi e (zero _) (.inl rfl) 10 (valid 10 (by decide)) 0 compare36
  have h1 := h0.temp a0 (by decide) (by decide)
  obtain ⟨q,b⟩ := h1.fixed.pos.compareRet e (m:=270) (by decide) h1.ret
  exact ⟨_,p0.trans (q),h1.finish b⟩

def equalLog (base : Address) (s : RAMMachine) (len : Nat) :=
  scanLog base s 0 len ++ ([quiet base (equalOff+28),touch base (equalOff+32) true (slot s 44) 8] ++
    equalRetLog base)

theorem equalRun (e : Entry p base s perm) (h : Scanning p base s z t (equalOff+4) 0 len) (room : len ≤ 48) :
    ∃ u, Path base t (equalLog base s len) u ∧ Answered p base s u (answer p s z len) := by
  obtain ⟨v,a,f⟩ := scanLoop (n:=len) e h room (by omega)
  obtain ⟨w,b,g⟩ := emitAnswer e f
  obtain ⟨u,c,j⟩ := equalReturn e g
  exact ⟨u,a.trans (b.trans c),j⟩

end Quic.PeerIDOk.RISCV64
