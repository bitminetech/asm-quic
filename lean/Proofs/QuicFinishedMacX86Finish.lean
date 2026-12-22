import Proofs.QuicFinishedMacX86Mac
import Proofs.QuicFinishedMacX86Restore

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within Delta inside plus Header)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {link : LinkProfile}

open Quic.ExpandLabel (collect collect_size)
open Quic.HkdfExtract.X86_64 (grants)
open Crypto.HMACSHA256.X86_64 (routineAddress entry)

abbrev low (s : Cpu) := spot s 592
abbrev salt (s t : Cpu) := some (collect t.mem.read (spot s 1496) 32)
abbrev macMessage (s t : Cpu) := some (collect t.mem.read (spot s 1552) 32)

theorem MacArgs.direct (h : MacArgs base os s t) (e : Entry os base s) (r : Supply os link base s) :
    Direct.DirectCall (hmacPC (win os) base) (low s) s.regs.rsi t (salt s t) (macMessage s t) := by
  have eq (n : Nat) : atByte (low s) n = spot s (592+n) := plus _ 592 n
  refine ⟨r.area,r.crypto _ h.data.result.frame,h.live,h.df,?_,?_,?_,?_,?_,?_,h.dst,
    collect_size _ _ _,collect_size _ _ _,?_,?_,?_⟩
  · rw [h.pc]
    exact (BitVec.add_zero _).symm
  · change canonical (t.mem.readSize .q t.regs.rsp) = true
    rw [h.sp,h.ret];exact e.codeValid 243 (by decide)
  · rw [eq];exact h.sp
  · rw [eq];exact h.key
  · rw [eq];exact h.message
  · rw [eq];exact h.scratch
  · rw [eq];exact encode e (k:=1472) (by decide) h.data.headers.salt
  · rw [eq];exact encode e (k:=1528) (by decide) h.data.headers.ikm
  · rw [eq];exact h.size

theorem MacArgs.done (h : MacArgs base os s t) (e : Entry os base s)
    (out : Direct.Effect (hmacPC (win os) base) (low s) s.regs.rsi t u (salt s t) (macMessage s t)) :
    Back base s u ∧ u.regs.rax = 0 ∧ u.flags.df = false ∧
      Post (bottom s) 1824 (pointers base s) (count s) s.mem.read u.mem.read := by
  have same (a : Val) (off : ¬ within (bottom s) 1768 a) (dst : ¬within s.regs.rsi 32 a) :
      u.mem.read a = t.mem.read a := by
    apply out.frame
    change ¬(within (low s) 840 a ∨ within (atByte (low s) 992) 160 a ∨ within s.regs.rsi 32 a)
    unfold low spot
    rw [plus]
    unfold within at off dst ⊢
    rw [e.stack.index (by decide),e.stack.index (by decide)]
    omega
  have result : Post (bottom s) 1824 (pointers base s) (count s) s.mem.read u.mem.read := by
    refine commit e.buffers h.data.result out.result ?_
    intro a away dst
    apply same _ _ dst
    unfold within at away ⊢
    omega
  refine ⟨⟨?_,out.live,?_,?_⟩,out.status,(congrArg (fun v => v.2.2.2.2.2) out.platform).trans h.df,result⟩
  · change u.rip = base+243
    have pc : u.rip = t.mem.readSize .q t.regs.rsp := out.pc
    rw [pc,h.sp,h.ret]
  · have sp : u.regs.rsp = atByte (low s) 848 := out.sp
    rw [sp,low,spot,plus]
    unfold atByte bottom
    bv_omega
  · intro a ha
    rcases ha with f | stk
    · exact (result.frame a (e.off.mp f.1) f.2.1 f.2.2).trans
        (prologueAway e 6 (by decide) (by
          have room := e.stackLower
          have off := f.1
          unfold stackFree outside at off
          unfold outside
          omega)).symm
    · have room := e.stackLower
      have pos := e.low
      let i := a.toNat - (bottom s).toNat
      have lo : 1768 ≤ i := by unfold i;omega
      have hi : i < 1824 := by unfold i;omega
      have eq : spot s i = a := by
        apply BitVec.eq_of_toNat_eq
        rw [spot,e.stack.index hi]
        unfold i
        omega
      have dst : ¬within s.regs.rsi 32 a :=
        fun hit => e.buffers.dst.apart a hit (by rw [← eq];exact inside e.stack.fits hi)
      refine (same a (by unfold within;omega) dst).trans ?_
      rw [← eq]
      exact h.data.saves i lo hi

#print axioms MacArgs.done

end Quic.FinishedMac.X86_64
