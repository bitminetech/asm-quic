import Proofs.QuicUnprotectRISCV64Send

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}





open Quic.InstallKeys.RISCV64 (wordRead)

def firstOut (base : Address) (s : RAMMachine) :=
  [touch base 320 false (pointers s).hp.sample 1,touch base 324 true (buf s) 1,quiet base 328]

theorem sendFirst (e : Entry p base s perm) (fit : (pointers s).fits) (h : Sending p base s t 320 4) :
    ∃ u, Path base t (firstOut base s) u ∧ Written p base s u 0 ∧
      Post (bottom s) 1824 (pointers s) (view p s).byteAt (view p u).byteAt 0 := by
  let a := (pointers s).hp.sample
  have grant : readAt p s a 1 := by
    simpa [a,atByte] using sampleGrant (p:=p) (s:=s) (i:=0) (by decide)
  obtain ⟨rd,pos⟩ := h.pos.load1 e h.source (.inr (valid 5 (by decide))) 7 (valid 7 (by decide))
    0 site320 (d:=a) (BitVec.add_zero _) grant (Nat.mod_one _)
  have obs : observe (offset base 320) 320 t = touch base 320 false a 1 := by
    simp only [observe,reg5 h.source];rfl
  rw [obs] at rd
  let x := (view p t).byteAt a
  let y := set t (offset base 324) 7 (x.setWidth 64)
  let z := store p y (offset base 328) (buf s) 1 ((x.setWidth 64).setWidth 8)
  have ptr : HasWord y 18 (buf s) := carried pos h.packet (by decide)
  obtain ⟨wr,done⟩ := pos.store1 e ptr (written pos (by decide))
    (.inr (valid 18 (by decide))) (.inr (valid 7 (by decide))) 0 site324
    (d:=buf s) (BitVec.add_zero _) (firstGrant fit) (Nat.mod_one _)
  have obs2 : observe (offset base 324) 324 y = touch base 324 true (buf s) 1 := by
    simp only [observe,reg18 ptr];rfl
  erw [obs2] at wr
  have same : ∀ c, c ≠ buf s → (view p z).byteAt c = (view p t).byteAt c :=
    offByte (t:=y) (next:=offset base 328) e (firstGrant fit) _
  have hit : within (pointers s).buf (pointers s).total.toNat (buf s) := by
    change within (pointers s).buf (pointers s).total.toNat (pointers s).buf
    unfold Args.fits at fit;unfold within;omega
  have slots := packetSlots (u:=z) e h.slots hit same
  have last : At p base s z 328 := done
  obtain ⟨status,ret⟩ := last.addi e (zero _) (.inl rfl) 10 (valid 10 (by decide)) 0 site328
  have sp : HasWord z 2 (stack s) := (carried pos h.sp (by decide)).stored
  refine ⟨_,rd.trans (wr.trans status),⟨ret,carried ret sp (by decide),written ret (by decide),slots⟩,
    h.data.finish (u:=(view p z).byteAt) e.buffers fit ?_ same⟩
  change (view p z).byteAt (buf s) = x
  unfold z
  rw [atByteStore];simp [BitVec.setWidth_setWidth_of_le]

def sendLog (base : Address) (s : RAMMachine) :=
  sendStart base ++ (sendLog0 base s ++ (sendLog1 base s ++
    (sendLog2 base s ++ (sendLog3 base s ++ (firstOut base s ++ restoreLog base (stack s))))))

theorem sendPath (e : Entry p base s perm) (fit : (pointers s).fits) (h : Unmasked p base s t) :
    ∃ u, Path base t (sendLog base s) u ∧ Returned p s u 0 := by
  obtain ⟨_,start,h0⟩ := beginSend e h
  obtain ⟨_,p0,h1⟩ := send0 e fit h0
  obtain ⟨_,p1,h2⟩ := send1 e fit h1
  obtain ⟨_,p2,h3⟩ := send2 e fit h2
  obtain ⟨_,p3,h4⟩ := send3 e fit h3
  obtain ⟨_,p4,ready,post⟩ := sendFirst e fit h4
  obtain ⟨u,last,pc,sp,nv,status,mem,frame⟩ := restorePath e ready
  refine ⟨u,start.trans (p0.trans (p1.trans (p2.trans (p3.trans (p4.trans last))))),
    pc,sp,nv,frame,status,?_⟩
  unfold view at post ⊢
  rw [mem];exact post

#print axioms sendPath
end Quic.Unprotect.RISCV64
