import Proofs.QuicAppKeysARM64InstallCall
import Proofs.QuicAppKeysARM64NextCall
namespace Quic.AppKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base delta a p : Address} {s t u v : State} {os : OS}



def clientLog (base : Address) : List Event :=
  [⟨base+28,4,[]⟩,⟨base+32,4,[]⟩,⟨base+36,4,[]⟩,⟨base+40,4,[]⟩,⟨base+44,4,[]⟩]

theorem clientPath (e : Entry base s) (r : Resident base s t) (pc7 : t.pc = base+28) :
    ∃ u, Path base t (clientLog base) u ∧ u.mem = t.mem ∧ Ready base s u .client (base+48) := by
  have code := r.image e
  let v7 := t
  have p7 := one (s:=v7) (k:=7) code (by decide) pc7 r.live dec7 (op7_eq _ _)
  let v8 := op7 v7
  have pc8 : v8.pc = base+32 := by
    change t.pc+4 = _
    rw [pc7,BitVec.add_assoc];rfl
  have p8 := one (s:=v8) (k:=8) code (by decide) pc8 r.live dec8 (op8_eq _ _)
  let v9 := op8 v8
  have pc9 : v9.pc = base+36 := by
    change v8.pc+4 = _
    rw [pc8,BitVec.add_assoc];rfl
  have p9 := one (s:=v9) (k:=9) code (by decide) pc9 r.live dec9 (op9_eq _ _)
  let v10 := op9 v9
  have pc10 : v10.pc = base+40 := by
    change v9.pc+4 = _
    rw [pc9,BitVec.add_assoc];rfl
  have p10 := one (s:=v10) (k:=10) code (by decide) pc10 r.live dec10 (op10_eq _ _)
  let v11 := op10 v10
  have pc11 : v11.pc = base+44 := by
    change v10.pc+4 = _
    rw [pc10,BitVec.add_assoc];rfl
  have p11 := one (s:=v11) (k:=11) code (by decide) pc11 r.live dec11 (op11_eq _ _)
  let v12 := op11 v11
  refine ⟨v12,p7.trans (p8.trans (p9.trans (p10.trans (p11)))),rfl,
    r.move rfl rfl rfl rfl rfl,?_,?_,?_⟩
  · change v11.pc+(-652) = _
    rw [pc11,BitVec.add_assoc]
    rw [secretPC,BitVec.sub_eq_add_neg]
    rfl
  · change v11.pc+4 = _
    rw [pc11,BitVec.add_assoc];rfl
  · change Quic.DeriveSecret.Args.mk (tls t) (tls t+184) (v8.pc+17528) 12
      (reg t 19+1832) = _
    rw [r.block,r.owner,pc8,BitVec.add_assoc]
    simp only [derive,literal,Side.src,atByte,BitVec.add_assoc,pointers,buffer,Side.slot] <;> rfl

def serverLog (base : Address) : List Event :=
  [⟨base+48,4,[]⟩,⟨base+52,4,[]⟩,⟨base+56,4,[]⟩,⟨base+60,4,[]⟩,⟨base+64,4,[]⟩]

theorem serverPath (e : Entry base s) (r : Resident base s t) (pc12 : t.pc = base+48) :
    ∃ u, Path base t (serverLog base) u ∧ u.mem = t.mem ∧ Ready base s u .server (base+68) := by
  have code := r.image e
  let v12 := t
  have p12 := one (s:=v12) (k:=12) code (by decide) pc12 r.live dec12 (op12_eq _ _)
  let v13 := op12 v12
  have pc13 : v13.pc = base+52 := by
    change t.pc+4 = _
    rw [pc12,BitVec.add_assoc];rfl
  have p13 := one (s:=v13) (k:=13) code (by decide) pc13 r.live dec13 (op13_eq _ _)
  let v14 := op13 v13
  have pc14 : v14.pc = base+56 := by
    change v13.pc+4 = _
    rw [pc13,BitVec.add_assoc];rfl
  have p14 := one (s:=v14) (k:=14) code (by decide) pc14 r.live dec14 (op14_eq _ _)
  let v15 := op14 v14
  have pc15 : v15.pc = base+60 := by
    change v14.pc+4 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p15 := one (s:=v15) (k:=15) code (by decide) pc15 r.live dec15 (op15_eq _ _)
  let v16 := op15 v15
  have pc16 : v16.pc = base+64 := by
    change v15.pc+4 = _
    rw [pc15,BitVec.add_assoc];rfl
  have p16 := one (s:=v16) (k:=16) code (by decide) pc16 r.live dec16 (op16_eq _ _)
  let v17 := op16 v16
  refine ⟨v17,p12.trans (p13.trans (p14.trans (p15.trans (p16)))),rfl,
    r.move rfl rfl rfl rfl rfl,?_,?_,?_⟩
  · change v16.pc+(-672) = _
    rw [pc16,BitVec.add_assoc]
    rw [secretPC,BitVec.sub_eq_add_neg]
    rfl
  · change v16.pc+4 = _
    rw [pc16,BitVec.add_assoc];rfl
  · change Quic.DeriveSecret.Args.mk (tls t) (tls t+184) (v13.pc+17520) 12
      (reg t 19+1864) = _
    rw [r.block,r.owner,pc13,BitVec.add_assoc]
    simp only [derive,literal,Side.src,atByte,BitVec.add_assoc,pointers,buffer,Side.slot] <;> rfl

def installLog (base : Address) : List Event :=
  [⟨base+68,4,[]⟩,⟨base+72,4,[]⟩,⟨base+76,4,[]⟩,⟨base+80,4,[]⟩]

theorem installPath (e : Entry base s) (r : Resident base s t) (pc17 : t.pc = base+68) :
    ∃ u, Path base t (installLog base) u ∧ u.mem = t.mem ∧ ReadyInstall base s u := by
  have code := r.image e
  let v17 := t
  have p17 := one (s:=v17) (k:=17) code (by decide) pc17 r.live dec17 (op17_eq _ _)
  let v18 := op17 v17
  have pc18 : v18.pc = base+72 := by
    change t.pc+4 = _
    rw [pc17,BitVec.add_assoc];rfl
  have p18 := one (s:=v18) (k:=18) code (by decide) pc18 r.live dec18 (op18_eq _ _)
  let v19 := op18 v18
  have pc19 : v19.pc = base+76 := by
    change v18.pc+4 = _
    rw [pc18,BitVec.add_assoc];rfl
  have p19 := one (s:=v19) (k:=19) code (by decide) pc19 r.live dec19 (op19_eq _ _)
  let v20 := op19 v19
  have pc20 : v20.pc = base+80 := by
    change v19.pc+4 = _
    rw [pc19,BitVec.add_assoc];rfl
  have p20 := one (s:=v20) (k:=20) code (by decide) pc20 r.live dec20 (op20_eq _ _)
  let v21 := op20 v20
  refine ⟨v21,p17.trans (p18.trans (p19.trans (p20))),rfl,
    r.move rfl rfl rfl rfl rfl,?_,?_,?_⟩
  · change v20.pc+(48) = _
    rw [pc20,BitVec.add_assoc]
    rfl
  · change v20.pc+4 = _
    rw [pc20,BitVec.add_assoc];rfl
  · change Quic.InstallKeys.Args.mk (reg t 19) 2 (reg t 19+1832) (reg t 19+1864)
      (Quic.InstallKeys.ARM64.childPC (installPC base)+4782) = _
    rw [poolPC,r.owner]
    rfl

def nextLog (base : Address) : List Event :=
  [⟨base+84,4,[]⟩]

theorem nextPath (e : Entry base s) (r : Resident base s t) (pc21 : t.pc = base+84) :
    ∃ u, Path base t (nextLog base) u ∧ u.mem = t.mem ∧ ReadyNext base s u := by
  have code := r.image e
  let v21 := t
  have p21 := one (s:=v21) (k:=21) code (by decide) pc21 r.live dec21 (op21_eq _ _)
  let v22 := op21 v21
  refine ⟨v22,p21,rfl,
    r.move rfl rfl rfl rfl rfl,?_,?_,?_⟩
  · change t.pc+(172) = _
    rw [pc21,BitVec.add_assoc]
    rfl
  · change t.pc+4 = _
    rw [pc21,BitVec.add_assoc];rfl
  · change Quic.NextRxKeys.Args.mk (reg t 19) _ _ (t.sp-176) = _
    rw [r.owner,r.sp]
    rfl

end Quic.AppKeys.ARM64
