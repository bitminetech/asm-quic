import Proofs.QuicPeerIDOkRISCV64Bytes
import Proofs.QuicPeerIDOkRISCV64Words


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

theorem At.copyRet (h : At p base s t (copyOff+48)) (e : Entry p base s perm)
    (even : m % 2 = 0) (ra : HasWord t 1 (offset base m)) :
    let u := jumped t (offset base (copyOff+50)) (offset base m)
    Path base t [quiet base (copyOff+48)] u ∧ At p base s u m := by
  have f := stageFrame h (offset base (copyOff+50))
  obtain ⟨zca,cfi⟩ := e.controls _ f
  have addr : (stage t (offset base (copyOff+50))).regs.get? .x1 = some (offset base m) :=
    (read_put_other _ _ _ _ (by decide)).trans ra
  have effect := run_link_return _ _ _ addr (read_put _ _ _) (aligned e (off:=m) even) zca cfi
  exact ⟨h.one e child48 _ effect (read_put _ _ _),read_put _ _ _,
    frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩

def coreLog (base : Address) (s : RAMMachine) (off len : Nat) :=
  testLog base copyOff ++ ([quiet base (copyOff+10)] ++
    (wordLog base s off 0 (len/8) ++
      (byteLog base copyOff s off (0+8*(len/8)) (len%8) ++
        [quiet base (copyOff+46),quiet base (copyOff+48)])))

theorem core (e : Entry p base s perm)
    (h : Moving p base s z t copyOff (copyOff+2) off m len 0)
    (fast : mask s off = 0) (extent : off+len ≤ 320) (room : len ≤ 128) (even : m % 2 = 0) :
    ∃ u, Path base t (coreLog base s off len) u ∧ Live p base s z u m off m len := by
  obtain ⟨b,l,j⟩ := testAlign e rfl h
  rw [if_neg (fun ne => ne fast)] at j
  obtain ⟨c,w,y,eight⟩ := beginWords e j
  obtain ⟨d,words,x⟩ := wordLoop (n:=len/8) e fast y extent room (by decide) (by omega) (by omega) eight
  obtain ⟨v,bytes,finish⟩ := byteLoop (n:=len%8) e rfl x extent room (by omega)
  obtain ⟨p1,a⟩ := finish.live.pos.addi e (zero _) (.inl rfl) 10 (valid 10 (by decide)) 0 child46
  have f := finish.live.other a (by decide) (by decide)
  obtain ⟨p2,b⟩ := a.copyRet e even (carried a (finish.ret rfl) (by decide))
  exact ⟨_,l.trans (w.trans (words.trans (bytes.trans (p1.trans p2)))),f.jump b⟩

theorem lowZero (v : Address) (al : v.toNat % 8 = 0) : v &&& 7#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 3).trans al

theorem maskClear (e : Entry p base s perm) (which : off = 136 ∨ off = 272) :
    mask s off = 0 := by
  have al : (cursor s off).toNat % 8 = 0 := by
    rcases which with rfl|rfl
    · exact slotAligned e (i:=17) (by decide)
    · exact slotAligned e (i:=34) (by decide)
  have src : (host s).toNat % 8 = 0 := tlsAligned e 320 (by decide) (by decide)
  rw [mask,BitVec.and_or_distrib_right,lowZero _ al,lowZero _ src,BitVec.or_zero];rfl

theorem Keep.hostBytes (h : Keep p s z t off k) (e : Entry p base s perm)
    (frame : Frame s t (writes p s)) (fit : k ≤ 128) :
    collect (view p t).byteAt (cursor s off) k = collect (view p s).byteAt (host s) k := by
  apply collect_same
  intro j hj
  rw [cursor,plus]
  refine (h.filled j hj).trans ?_
  rw [hostAt]
  exact view_agrees frame _ (e.tlsSep _ (by omega))

end Quic.PeerIDOk.RISCV64
