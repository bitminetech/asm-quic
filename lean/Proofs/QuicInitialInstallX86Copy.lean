import Expected.QuicInitialInstallX86CopyEntry
import Proofs.QuicInstallKeysX86Grants
import Proofs.QuicCopyX86_64
import Proofs.QuicInitialInstallTransfers
import Proofs.QuicInitialInstallX86Ready
namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


open Quic.InstallKeys (Direction)
open Quic.InstallKeys.X86_64 (wordRead)
variable {d : Direction} {done : List UInt8}

def source (base : Val) (s : Cpu) (d : Direction) :=
  fromKey (spot s 1968) (role (pointers base s) s.mem.read) d

def target (base : Val) (s : Cpu) (d : Direction) := dest (pointers base s) d

structure Held (base : Val) (s t : Cpu) (done : List UInt8) : Prop where
  data : Prepared (bottom s) 2144 (pointers base s) (count s) s.mem.read t.mem.read (spot s 1968) done
  live : t.ms = none
  df : t.flags.df = false
  stable : Stable s t.mem
  conn : t.regs.rbx = s.regs.rbx
  space : t.regs.rbp = s.regs.rbx+344
  client : t.regs.r12 = spot s 1968
  server : t.regs.r13 = spot s 2016

def next (base : Val) (s : Cpu) (done : List UInt8) (d : Direction) :=
  done ++ material (input (pointers base s) (count s) s.mem.read) d

structure ForCopy (base : Val) (s t : Cpu) (done : List UInt8) (d : Direction) (ret : Nat) : Prop where
  held : Held base s t done
  pc : t.rip = copyPC base
  sp : t.regs.rsp = spot s 1928
  fromAddr : t.regs.rsi = source base s d
  toAddr : t.regs.rdi = target base s d
  ptr : t.regs.rdx = spot s 2064
  amount : t.mem.readSize .q (spot s 2064) = 48
  saved : t.mem.readSize .q (spot s 1928) = atByte base ret

theorem ForCopy.entry (h : ForCopy base s t done d ret) (e : Entry os base s) (r : CopyCode base s)
    (resume : ret < 260) :
    ∃ entry : Quic.Copy.X86_64.Entry (copyPC base) t, entry.count = 48 := by
  have g := e.stack
  have b := e.buffers.target d
  have span := keySpan (i:=1968) g (by decide) (role (pointers base s) s.mem.read) d
  refine ⟨⟨h.pc,h.held.live,h.held.df,?_,48,?_,by decide,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i hi
    have sep := r.separate i hi
    exact (h.held.stable _ (.inl sep)).trans ((prologueAway e 6 (by decide)
      (by have := sep.1;unfold stackFree outside at this;unfold outside;omega)).trans (r.loaded _ hi))
  · rw [h.ptr,h.amount];rfl
  · rw [h.fromAddr];exact span.1
  · rw [h.toAddr];exact b.bound
  · rw [h.toAddr,h.fromAddr]
    exact fun a hit x => b.apart a hit (Quic.InitialDerive.inStack g (i:=1968) (j:=96)
      (by decide) _ (span.2 a x))
  · rw [h.toAddr]
    intro a hit i hi eq
    subst a
    exact (r.separate i hi).2.2 (e.buffers.keys d hit)
  · rw [h.toAddr,h.sp]
    intro a hit i hi eq
    apply b.apart a hit
    subst a
    change within _ _ (atByte (spot s 1928) i)
    rw [spot,plus];exact g.absolute (by omega)
  · rw [h.toAddr,h.ptr]
    intro a hit i hi eq
    apply b.apart a hit
    subst a
    change within _ _ (atByte (spot s 2064) i)
    rw [spot,plus];exact g.absolute (by omega)
  · rw [h.sp,spot,g.mod16 (by decide)]
  · rw [h.toAddr,h.fromAddr,h.ptr]
    exact ⟨e.buffers.aligned e.connAligned d,
      keyAligned (i:=1968) g (by decide) (by decide) _ d,g.mod8 (by decide) (by decide)⟩
  · rw [h.sp,h.saved];exact e.codeValid ret resume

def copyLog (base : Val) (s : Cpu) (d : Direction) :=
  Quic.Copy.X86_64.expectedTrace (copyPC base) (target base s d) (source base s d)
    (spot s 2064) (spot s 1928) 48

theorem ForCopy.run (h : ForCopy base s t done d ret) (e : Entry os base s) (r : CopyCode base s)
    (resume : ret < 260) (atPos : 272 + done.length = d.start) :
    ∃ u, Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s d) t u ∧
      u.rip = atByte base ret ∧ u.regs.rsp = spot s 1936 ∧ Held base s u (next base s done d) := by
  obtain ⟨entry,eq⟩ := h.entry e r resume
  obtain ⟨u,run,rip,live,regs,same,data⟩ := Quic.Copy.X86_64.call _ _ entry
  rw [h.toAddr,h.fromAddr,h.ptr,h.sp,eq] at run
  rw [h.sp,h.saved] at rip
  rw [h.toAddr,h.fromAddr,eq] at data
  have outside : ∀ a, ¬within (target base s d) 48 a → u.mem.read a = t.mem.read a := by
    intro a off
    rw [data,if_neg (show ¬ Quic.Copy.Inside (target base s d) 48 a from off)]
  refine ⟨u,run,rip,?_,h.held.data.transfer e.buffers e.stack (by decide) d atPos ?_ outside,
    live,(congrArg (fun z => z.1.df) same).trans h.held.df,?_,?_,?_,?_,?_⟩
  · rw [regs]
    change t.regs.rsp+8 = _
    rw [h.sp];exact plus _ 1928 8
  · intro i hi
    have fit : (target base s d).toNat + 48 ≤ 2^64 := (e.buffers.target d).bound
    change u.mem.read (atByte (target base s d) i) = _
    rw [data,if_pos (show Quic.Copy.Inside (target base s d) 48 _ from inside fit hi)]
    have diff : (atByte (target base s d) i).toNat - (target base s d).toNat = i := by
      rw [Quic.DeriveKeys.pos fit hi];omega
    rw [diff];rfl
  · intro a ha
    refine (outside a ?_).trans (h.held.stable a ha)
    intro hit
    rcases ha with f|saved
    · exact f.2.2 (e.buffers.keys d hit)
    · apply (e.buffers.target d).apart a hit
      rw [within,e.low];have := e.stackLower;omega
  · rw [regs];exact h.held.conn
  · rw [regs];exact h.held.space
  · rw [regs];exact h.held.client
  · rw [regs];exact h.held.server

#print axioms ForCopy.run
end Quic.InitialInstall.X86_64
