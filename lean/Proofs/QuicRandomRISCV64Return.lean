import Proofs.QuicRandomRISCV64Words
import Proofs.QuicRandomRISCV64Bytes


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len : Nat} {next v x y : Address}

theorem At.copyRet (h : At p base s t (copyOff+48)) (e : Entry p base s perm)
    (ra : HasWord t 1 (offset base 134)) :
    let u := jumped t (offset base (copyOff+50)) (offset base 134)
    Path base t [quiet base (copyOff+48)] u ∧ At p base s u 134 := by
  have f := stageFrame h (offset base (copyOff+50))
  obtain ⟨zca,cfi⟩ := e.controls _ f
  have addr : (stage t (offset base (copyOff+50))).regs.get? .x1 = some (offset base 134) :=
    (read_put_other _ _ _ _ (by decide)).trans ra
  have effect := run_link_return _ _ _ addr (read_put _ _ _) (aligned e (off:=134) (by decide)) zca cfi
  exact ⟨h.one e child48 _ effect (read_put _ _ _),read_put _ _ _,
    frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩

def resumeLog (base : Address) (s : RAMMachine) :=
  [quiet base (copyOff+46),quiet base (copyOff+48),access base 134 false (slot s 27),quiet base 136]

structure Sent (p : Placement) (base : Address) (s z t : RAMMachine) (off m len : Nat) : Prop where
  live : Live p base s z t 184 off m len
  dest : HasWord t 10 (cursor s (off+len))

theorem resume (e : Entry p base s perm)
    (h : Moving p base s z t copyOff (copyOff+46) off m len len) :
    ∃ u, Path base t (resumeLog base s) u ∧ Sent p base s z u off m len := by
  obtain ⟨p1,a⟩ := h.live.pos.addi e (zero _) (.inl rfl) 10 (valid 10 (by decide)) 0 child46
  have f := h.live.other a (by decide) (by decide)
  obtain ⟨p2,b⟩ := a.copyRet e (carried a (h.ret rfl) (by decide))
  have g := f.jump b
  obtain ⟨p3,c⟩ := b.load8 e g.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide))
    216 site134 (d:=slot s 27) rfl (.inl ⟨rfl,27,by decide,rfl⟩) (slotAligned e (by decide))
  have seen : ∀ u, HasWord u 2 (stack s) → observe (offset base 134) 134 u =
      access base 134 false (slot s 27) := by
    intro u v;simp only [observe,access,reg2 v];rfl
  have endVal := lastJump b (lastSet a h.last)
  unfold rd at endVal
  rw [seen _ g.sp,endVal] at p3
  rw [endVal] at c
  have j := g.other c (by decide) (by decide)
  obtain ⟨p4,d⟩ := c.go (dest:=184) e 48 site136 (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  exact ⟨_,p1.trans (p2.trans (p3.trans p4)),j.jump d,(written c (by decide)).jump⟩

def slowLog (base : Address) (s : RAMMachine) (off len : Nat) :=
  slowStart base s ++ (testLog base 138 ++ byteLog base 138 s off 0 len)

def fastLog (base : Address) (s : RAMMachine) (off len : Nat) :=
  fastStart base s ++ (testLog base copyOff ++ ([quiet base (copyOff+10)] ++
    (wordLog base s off 0 (len/8) ++
      (byteLog base copyOff s off (0+8*(len/8)) (len%8) ++ resumeLog base s))))

def transferLog (base : Address) (s : RAMMachine) (off len : Nat) :=
  gateLog base ++ if mask s off ≠ 0 then slowLog base s off len else fastLog base s off len

theorem transfer (e : Entry p base s perm) (h : Selected p base s z t off m len)
    (extent : off+len ≤ size s) (room : len ≤ 32) :
    ∃ u, Path base t (transferLog base s off len) u ∧ Sent p base s z u off m len := by
  obtain ⟨v,q,f⟩ := gate e h
  unfold transferLog
  by_cases slow : mask s off ≠ 0
  · rw [if_pos slow] at f ⊢
    obtain ⟨a,r,g⟩ := inlineStart e f
    obtain ⟨b,l,j⟩ := testAlign (root:=138) e (.inl rfl) g
    rw [if_pos slow] at j
    obtain ⟨u,tail,finish⟩ := byteLoop (n:=len) e (.inl rfl) j extent room (by omega)
    exact ⟨u,q.trans (r.trans (l.trans tail)),finish.live,finish.dest⟩
  · rw [if_neg slow] at f ⊢
    obtain ⟨a,r,g⟩ := nestedStart e f
    obtain ⟨b,l,j⟩ := testAlign e (.inr rfl) g
    rw [if_neg slow] at j
    obtain ⟨c,w,y,eight⟩ := beginWords e j
    obtain ⟨d,words,x⟩ := wordLoop (n:=len/8) e (by exact Classical.byContradiction slow) y
      extent room (by decide) (by omega) (by omega) eight
    obtain ⟨v,bytes,finish⟩ := byteLoop (n:=len%8) e (.inr rfl) x extent room (by omega)
    obtain ⟨u,tail,last⟩ := resume e finish
    exact ⟨u,q.trans (r.trans (l.trans (w.trans (words.trans (bytes.trans tail))))),last⟩

def tailLog (base : Address) := [quiet base 184,quiet base 186]

theorem back (e : Entry p base s perm) (h : Sent p base s z t off m len)
    (extent : off+len+m = size s) :
    ∃ u, Path base t (tailLog base) u ∧ Head p base s (off+len) m u ∧ Keep p s z u off len := by
  obtain ⟨p1,a⟩ := h.live.pos.addReg e (zero _) h.dest (.inl rfl) (.inr (valid 10 (by decide)))
    18 (valid 18 (by decide)) site184
  rw [show (0 : Address) + cursor s (off+len) = cursor s (off+len) by simp] at p1 a
  obtain ⟨p2,b⟩ := a.go (dest:=32) e (-154) site186 (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  have g := (h.live.other a (by decide) (by decide)).jump b
  exact ⟨_,p1.trans p2,⟨b.pc,g.sp,g.bp,(written a (by decide)).jump,g.rem,extent,g.init,b.frame,g.keep.slots⟩,
    g.keep⟩

end Quic.Random.RISCV64
